#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
FreePyQuizBot — python-telegram-bot (PTB v21+) port, ready for Render.

Run modes
  * Render / any host with a public URL  -> webhook (WEBHOOK_URL or RENDER_EXTERNAL_URL is set)
  * Local / Pydroid                      -> long polling (no URL set)

Storage
  * MONGO_URI set  -> MongoDB (recommended; Render disk is ephemeral)
  * otherwise      -> JSON files in DATA_DIR (fine for local testing only)

Env vars: BOT_TOKEN (required), OWNER_ID, MONGO_URI, DB_NAME, GEMINI_API_KEY, GEMINI_MODEL,
          WEBHOOK_URL, KEEPALIVE (default 1), DATA_DIR, PORT (Render sets it)
"""
import asyncio
import base64
import copy
import functools
import hashlib
import io
import json
import logging
import os
import random
import re
import secrets
import time
import zipfile
from collections import Counter
from datetime import datetime, timedelta, timezone
from html import escape, unescape

import httpx
import psutil
from telegram import (Bot, BotCommand, BotCommandScopeAllGroupChats, BotCommandScopeChat, ForceReply,
                      InlineKeyboardButton as Btn, InlineKeyboardMarkup as Kb, InlineQueryResultArticle,
                      InlineQueryResultsButton, InputTextMessageContent, LinkPreviewOptions, Poll, Update)
from telegram.constants import ChatType, ParseMode
from telegram.error import BadRequest, Forbidden, RetryAfter, TelegramError
from telegram.ext import (ApplicationBuilder, ChosenInlineResultHandler, ApplicationHandlerStop, CallbackQueryHandler, ChatMemberHandler,
                          CommandHandler, ContextTypes, Defaults, InlineQueryHandler, MessageHandler,
                          PollAnswerHandler, TypeHandler, filters)

logging.basicConfig(format="%(asctime)s %(levelname)s %(name)s: %(message)s", level=logging.INFO)
logging.getLogger("httpx").setLevel(logging.WARNING)
log = logging.getLogger("quizbot")

# ───────────────────────────── config ─────────────────────────────
BOT_TOKEN = os.environ["BOT_TOKEN"]
OWNER_ID = int(os.getenv("OWNER_ID", "0") or 0)
MONGO_URI = os.getenv("MONGO_URI", "")
DB_NAME = os.getenv("DB_NAME", "freepyquizbot")
GEMINI_API_KEY = os.getenv("GEMINI_API_KEY", "")
GEMINI_MODEL = os.getenv("GEMINI_MODEL", "gemini-2.5-flash")
BASE_URL = (os.getenv("WEBHOOK_URL") or os.getenv("RENDER_EXTERNAL_URL") or "").rstrip("/")
PORT = int(os.getenv("PORT", "10000"))
DATA_DIR = os.getenv("DATA_DIR", "./data")
KEEPALIVE = os.getenv("KEEPALIVE", "1") != "0"

# Force-subscribe: bot use karne ke liye in channels ka member hona zaroori hai.
# Bot ko dono channels me ADMIN banana zaroori hai, warna membership check nahi ho sakta.
FSUB_CHANNELS = [("साधना मार्ग", "NIKUNJSP"), ("निकुंज श्रीपदम BOT", "NIKUNJSPBOT")]   # (naam, @username)
FSUB_ON = os.getenv("FSUB", "1") != "0"
IST = timezone(timedelta(hours=5, minutes=30))
START_TS = time.time()
LETTERS = "ABCDEFGHIJ"
PAGE = 8
INLINE_TTL = 600

Ctx = ContextTypes.DEFAULT_TYPE

# ───────────────────────────── storage ─────────────────────────────
_mongo_client = None
_mongo = None
if MONGO_URI:
    from pymongo import AsyncMongoClient
    _mongo_client = AsyncMongoClient(MONGO_URI, serverSelectionTimeoutMS=10000)
    _mongo = _mongo_client[DB_NAME]
else:
    os.makedirs(DATA_DIR, exist_ok=True)
    log.warning("MONGO_URI not set -> using local JSON files (data is lost on Render redeploy).")


class Col:
    """Tiny async collection: MongoDB when configured, JSON file otherwise."""

    def __init__(self, name):
        self.name = name
        self.m = _mongo[name] if _mongo is not None else None
        self.path = os.path.join(DATA_DIR, name + ".json")
        self.mem = {}
        if self.m is None and os.path.exists(self.path):
            try:
                with open(self.path, encoding="utf-8") as f:
                    self.mem = {str(d["_id"]): d for d in json.load(f)}
            except Exception:
                log.exception("could not load %s", self.path)

    def _save(self):
        tmp = self.path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(list(self.mem.values()), f, ensure_ascii=False)
        os.replace(tmp, self.path)

    async def get(self, _id):
        if self.m is not None:
            return await self.m.find_one({"_id": _id})
        d = self.mem.get(str(_id))
        return copy.deepcopy(d) if d else None

    async def put(self, _id, doc):
        doc = dict(doc)
        doc["_id"] = _id
        if self.m is not None:
            await self.m.replace_one({"_id": _id}, doc, upsert=True)
        else:
            self.mem[str(_id)] = copy.deepcopy(doc)
            self._save()

    async def delete(self, _id):
        if self.m is not None:
            await self.m.delete_one({"_id": _id})
        else:
            self.mem.pop(str(_id), None)
            self._save()

    @staticmethod
    def _match(d, flt):
        return all(d.get(k) == v for k, v in (flt or {}).items())

    async def find(self, flt=None, sort=None, limit=0):
        if self.m is not None:
            cur = self.m.find(flt or {})
            if sort:
                cur = cur.sort(sort[0], sort[1])
            if limit:
                cur = cur.limit(limit)
            return await cur.to_list()
        docs = [copy.deepcopy(d) for d in self.mem.values() if self._match(d, flt)]
        if sort:
            docs.sort(key=lambda d: d.get(sort[0], 0), reverse=sort[1] < 0)
        return docs[:limit] if limit else docs

    async def count(self, flt=None):
        if self.m is not None:
            return await self.m.count_documents(flt or {})
        return sum(1 for d in self.mem.values() if self._match(d, flt))

    async def delete_many(self, flt):
        if self.m is not None:
            r = await self.m.delete_many(flt)
            return r.deleted_count
        ids = [k for k, d in self.mem.items() if self._match(d, flt)]
        for k in ids:
            self.mem.pop(k)
        if ids:
            self._save()
        return len(ids)


quizzes, users, creators, attempts = Col("quizzes"), Col("users"), Col("creators"), Col("attempts")
premium, banned, groups, schedules = Col("premium"), Col("banned"), Col("groups"), Col("schedules")
gemini_keys, limits, mistakes = Col("gemini_keys"), Col("limits"), Col("mistakes")
reviews, settings = Col("reviews"), Col("settings")
ALL_COLS = [quizzes, users, creators, attempts, premium, banned, groups, schedules, gemini_keys, mistakes,
            reviews, settings]

# ───────────────────────────── runtime state ─────────────────────────────
SESSIONS = {}        # chat_id -> running quiz session
POLL_INDEX = {}      # poll_id -> chat_id
BANNED = set()
SEEN = set()
INLINE_SOLVE = {}    # token -> (question, ts, uid)
MP_PENDING = {}      # token -> (exam, uid)
HANDLERS = []


def cmd(*names):
    def deco(fn):
        HANDLERS.append(CommandHandler(list(names), fn))
        return fn
    return deco


def cb(pattern):
    def deco(fn):
        HANDLERS.append(CallbackQueryHandler(fn, pattern=pattern))
        return fn
    return deco


def owner_only(fn):
    @functools.wraps(fn)
    async def w(update, context):
        if not OWNER_ID or update.effective_user.id != OWNER_ID:
            return
        return await fn(update, context)
    return w


# ───────────────────────────── helpers ─────────────────────────────
def now():
    return int(time.time())


def esc(s):
    return escape(str(s))


def trunc(s, n):
    s = str(s)
    return s if len(s) <= n else s[:n - 1] + "…"


def uname(u):
    return u.full_name or (("@" + u.username) if u.username else str(u.id))


def new_id():
    return secrets.token_hex(4)


def fmt(x):
    return f"{round(x, 2):g}"


def compact(n):
    return f"{n/1000:.1f}K" if n >= 1000 else str(n)


def chunks(text, n=3800):
    out = []
    while len(text) > n:
        cut = text.rfind("\n", 0, n)
        cut = cut if cut > n // 2 else n
        out.append(text[:cut])
        text = text[cut:].lstrip("\n")
    out.append(text)
    return out


def fr(update):
    return None if update.effective_chat.type == ChatType.PRIVATE else ForceReply(selective=True)


async def say(update, text, **kw):
    return await update.effective_message.reply_text(text, **kw)


async def reply_long(msg, text, rich=True, **kw):
    """Send (AI) text. rich=True converts Markdown -> Telegram HTML; falls back to plain text on parse errors."""
    for part in chunks(md_to_tg(text) if rich else text):
        try:
            await msg.reply_text(part, **kw)
        except BadRequest:
            await msg.reply_text(unescape(re.sub(r"<[^>]+>", "", part)), parse_mode=None, **kw)


def autodelete(context, msg, secs=6):
    async def _del(ctx):
        try:
            await ctx.bot.delete_message(*ctx.job.data)
        except TelegramError:
            pass
    context.job_queue.run_once(_del, secs, data=(msg.chat_id, msg.message_id))


async def is_premium(uid):
    return bool(uid == OWNER_ID or await premium.get(uid))


async def use_limit(uid, key, free, prem):
    _id = f"{uid}:{key}:{datetime.now(IST):%Y%m%d}"
    d = await limits.get(_id) or {"n": 0}
    if d["n"] >= (prem if await is_premium(uid) else free):
        return False
    d["n"] += 1
    await limits.put(_id, d)
    return True


async def refund_limit(uid, key):
    _id = f"{uid}:{key}:{datetime.now(IST):%Y%m%d}"
    d = await limits.get(_id)
    if d and d["n"] > 0:
        d["n"] -= 1
        await limits.put(_id, d)


async def user_is_admin(context, chat_id, uid):
    if uid == OWNER_ID or chat_id > 0:
        return True
    try:
        m = await context.bot.get_chat_member(chat_id, uid)
        return m.status in ("administrator", "creator")
    except TelegramError:
        return False


async def need_admin(update, context):
    m, chat = update.effective_message, update.effective_chat
    if m.sender_chat and m.sender_chat.id == chat.id:      # anonymous admin
        return True
    if await user_is_admin(context, chat.id, update.effective_user.id):
        return True
    await m.reply_text("🔒 Ye command sirf group admins ke liye hai.")
    return False


# ───────────────────────────── Gemini (REST) ─────────────────────────────
async def _gemini_raw(uid, prompt=None, *, parts=None, system=None, json_mode=False, search=False, timeout=180, max_tokens=None):
    d = await gemini_keys.get(uid)
    key = (d or {}).get("key") or GEMINI_API_KEY
    if not key:
        raise RuntimeError("Gemini API key nahi mili. Private chat me /setaikey <key> bhejein "
                           "(free key: aistudio.google.com/apikey).")
    payload = {"contents": [{"role": "user", "parts": parts or [{"text": prompt}]}]}
    NOTEX = "Never use LaTeX or $ math delimiters. Write math in plain text with unicode symbols (×, ÷, ², √, °, ½, π) and fractions as a/b."
    payload["systemInstruction"] = {"parts": [{"text": (system + "\n\n" + NOTEX) if system else NOTEX}]}
    gc = {}
    if json_mode:
        gc["responseMimeType"] = "application/json"
    if max_tokens:
        gc["maxOutputTokens"] = max_tokens
    if gc:
        payload["generationConfig"] = gc
    if search:
        payload["tools"] = [{"google_search": {}}]
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{GEMINI_MODEL}:generateContent"
    async with httpx.AsyncClient(timeout=timeout) as c:
        r = await c.post(url, headers={"x-goog-api-key": key}, json=payload)
    if r.status_code != 200:
        raise RuntimeError(f"Gemini error {r.status_code}: {r.text[:250]}")
    cand = (r.json().get("candidates") or [{}])[0]
    text = "".join(p.get("text", "") for p in cand.get("content", {}).get("parts", []))
    if not text.strip():
        raise RuntimeError("Gemini ne khali jawab diya (safety filter ho sakta hai).")
    gm = cand.get("groundingMetadata", {}).get("groundingChunks", [])
    sources = [(c["web"].get("title", ""), c["web"]["uri"]) for c in gm if "web" in c][:5]
    return text, sources


async def gemini(uid, prompt=None, **kw):
    return (await _gemini_raw(uid, prompt, **kw))[0]


def parse_json(text):
    t = text.strip()
    t = re.sub(r"^```(?:json)?\s*|\s*```$", "", t)
    try:
        return json.loads(t)
    except Exception:
        a, b = t.find("["), t.rfind("]")
        if a != -1 and b > a:
            return json.loads(t[a:b + 1])
        raise


# ───────────────────────────── quiz parsing / rendering ─────────────────────────────
OPT_RE = re.compile(r"^\s*\(?([A-Ja-j])[\)\.:]\s*(.+)$")
ANS_RE = re.compile(r"^\s*(?:ans(?:wer)?|उत्तर|correct(?: answer)?)\s*[:\-–]\s*\(?([A-Ja-j1-9])\)?", re.I)
EXP_RE = re.compile(r"^\s*(?:exp(?:lanation)?|व्याख्या|solution)\s*[:\-–]\s*(.*)", re.I)
QPREFIX = re.compile(r"^\s*(?:Q(?:uestion)?\s*\.?\s*\d+\s*[\)\.:\-]?|Q(?:uestion)?\s*[\)\.:\-]|\d+\s*[\)\.:\-])\s*", re.I)


# ───────────────────────────── LaTeX -> readable unicode ─────────────────────────────
_VULG = {("1", "2"): "½", ("1", "3"): "⅓", ("2", "3"): "⅔", ("1", "4"): "¼", ("3", "4"): "¾", ("1", "5"): "⅕",
         ("2", "5"): "⅖", ("3", "5"): "⅗", ("4", "5"): "⅘", ("1", "6"): "⅙", ("5", "6"): "⅚", ("1", "8"): "⅛",
         ("3", "8"): "⅜", ("5", "8"): "⅝", ("7", "8"): "⅞"}
_SUP = str.maketrans("0123456789+-=()n", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿ")
_SUB = str.maketrans("0123456789+-=()", "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎")
_TEX_SYM = {"times": "×", "div": "÷", "pm": "±", "mp": "∓", "cdot": "·", "leq": "≤", "le": "≤", "geq": "≥", "ge": "≥",
            "neq": "≠", "ne": "≠", "approx": "≈", "infty": "∞", "pi": "π", "theta": "θ", "alpha": "α", "beta": "β",
            "gamma": "γ", "delta": "δ", "Delta": "Δ", "lambda": "λ", "mu": "μ", "sigma": "σ", "omega": "ω", "Omega": "Ω",
            "phi": "φ", "rho": "ρ", "rightarrow": "→", "to": "→", "leftarrow": "←", "Rightarrow": "⇒", "therefore": "∴",
            "degree": "°", "circ": "°", "angle": "∠", "perp": "⊥", "parallel": "∥", "sum": "Σ", "int": "∫",
            "propto": "∝", "in": "∈", "subset": "⊂", "cup": "∪", "cap": "∩", "ldots": "…", "dots": "…", "%": "%"}
_FRAC_RE = re.compile(r"\\[dt]?frac\s*\{([^{}]*)\}\s*\{([^{}]*)\}")
_MIXED_RE = re.compile(r"(\d)\s*\\[dt]?frac\s*\{(\d+)\}\s*\{(\d+)\}")


def latex_to_text(s):
    """Turn LaTeX like \\(23\\frac{1}{2}^{\\circ}\\) into 23½° so PDFs/PPTs/polls read cleanly."""
    s = str(s)
    if "\\" not in s and "$" not in s and "^{" not in s:
        return s
    s = re.sub(r"\\[\(\)\[\]]", "", s)
    s = re.sub(r"\$\$?", "", s)
    s = re.sub(r"\\(?:left|right|big|Big|displaystyle|,|;|:|!|quad|qquad)", " ", s)
    s = _MIXED_RE.sub(lambda m: m.group(1) + _VULG.get((m.group(2), m.group(3)), f" {m.group(2)}/{m.group(3)}"), s)
    def _pw(x):
        x = x.strip()
        return x if re.fullmatch(r"[\w.]+", x) else f"({x})"
    for _ in range(4):
        s = _FRAC_RE.sub(lambda m: _VULG.get((m.group(1).strip(), m.group(2).strip()), f"{_pw(m.group(1))}/{_pw(m.group(2))}"), s)
    s = re.sub(r"\\sqrt\s*\{([^{}]*)\}", lambda m: "√" + (m.group(1) if re.fullmatch(r"\w+", m.group(1)) else f"({m.group(1)})"), s)
    s = re.sub(r"\\sqrt\s*(\w)", r"√\1", s)
    s = re.sub(r"\\(?:text|mathrm|mathbf|textbf|mathit|operatorname)\s*\{([^{}]*)\}", r"\1", s)
    s = re.sub(r"\^\s*\{\s*\\circ\s*\}|\^\s*\\circ", "°", s)
    s = re.sub(r"\^\s*\{([^{}]*)\}", lambda m: m.group(1).translate(_SUP) if re.fullmatch(r"[0-9+\-=()n]+", m.group(1)) else "^(" + m.group(1) + ")", s)
    s = re.sub(r"\^\s*([0-9n])", lambda m: m.group(1).translate(_SUP), s)
    s = re.sub(r"_\s*\{([^{}]*)\}", lambda m: m.group(1).translate(_SUB) if re.fullmatch(r"[0-9+\-=()]+", m.group(1)) else "_" + m.group(1), s)
    s = re.sub(r"_\s*([0-9])", lambda m: m.group(1).translate(_SUB), s)
    s = re.sub(r"\\([A-Za-z]+|%)", lambda m: _TEX_SYM.get(m.group(1), ""), s)
    s = s.replace("\\%", "%").replace("\\", "")
    s = re.sub(r"\{([^{}]*)\}", r"\1", s)
    return re.sub(r"[ \t]{2,}", " ", s).strip()


_MATH_MARK = re.compile(r"\$\$|\$[^$\n]+\$|\\[A-Za-z]+|\^\{")


def fix_math(text):
    """Clean LaTeX in AI replies (outside ``` code fences) so Telegram shows readable text."""
    parts = re.split(r"(```.*?```)", str(text), flags=re.S)
    for i in range(0, len(parts), 2):
        seg = parts[i]
        if _MATH_MARK.search(seg):
            lead, trail = seg[:len(seg) - len(seg.lstrip())], seg[len(seg.rstrip()):]
            parts[i] = lead + latex_to_text(seg) + trail
    return "".join(parts)


def clean_quiz(quiz):
    """Copy of a stored quiz with math text cleaned (for exports)."""
    try:
        out = dict(quiz)
        out["questions"] = [dict(x, q=latex_to_text(x["q"]), options=[latex_to_text(o) for o in x["options"]],
                                 exp=latex_to_text(x.get("exp", ""))) for x in quiz["questions"]]
        return out
    except Exception:
        return quiz


def norm_q(d):
    try:
        q = latex_to_text(d["q"]).strip()
        opts = [latex_to_text(o).strip() for o in d["options"] if str(o).strip()]
        a = int(d["answer"])
    except Exception:
        return None
    if not q or not 2 <= len(opts) <= 10 or not 0 <= a < len(opts):
        return None
    return {"q": q[:1000], "options": [o[:200] for o in opts], "answer": a, "exp": latex_to_text(d.get("exp") or "")[:400]}


def parse_questions(text):
    out = []
    for block in re.split(r"\n\s*\n+|\n-{3,}\n", text.replace("\r", "")):
        q_lines, opts, exp, mode, ans = [], [], [], "q", None
        for line in block.strip().split("\n"):
            if not line.strip():
                continue
            m = EXP_RE.match(line)
            if m:
                mode = "e"
                exp.append(m.group(1))
                continue
            m = ANS_RE.match(line)
            if m:
                ans = m.group(1)
                mode = "a"
                continue
            m = OPT_RE.match(line)
            if m and q_lines and mode in ("q", "o"):
                t = m.group(2).strip()
                if t.endswith("✅"):
                    t = t[:-1].strip()
                    ans = LETTERS[len(opts)]
                opts.append(t)
                mode = "o"
                continue
            if mode == "q":
                q_lines.append(line.strip())
            elif mode == "o" and opts:
                opts[-1] += " " + line.strip()
            elif mode == "e":
                exp.append(line.strip())
        if not q_lines or len(opts) < 2 or ans is None:
            continue
        q_lines[0] = QPREFIX.sub("", q_lines[0], count=1)
        a = int(ans) - 1 if ans.isdigit() else LETTERS.index(ans.upper())
        q = norm_q({"q": "\n".join(q_lines), "options": opts, "answer": a, "exp": " ".join(exp)})
        if q:
            out.append(q)
    return out


# ───────────────────────────── HTML quiz import ─────────────────────────────
_HTML_DROP = re.compile(r"<(style|script)\b.*?</\1>", re.S | re.I)
_NUM_PREFIX = re.compile(r"^\s*\d{1,3}\s*[\.\)]\s*")


def html_text(x):
    """HTML snippet -> clean plain text (drops <style>/<script>, keeps line breaks)."""
    x = _HTML_DROP.sub(" ", str(x))
    x = re.sub(r"<br\s*/?>|</p>|</div>|</li>", "\n", x, flags=re.I)
    x = latex_to_text(unescape(re.sub(r"<[^>]+>", "", x)))
    x = re.sub(r"[ \t\u00a0]+", " ", x)
    return re.sub(r"\s*\n\s*", "\n", x).strip()


def short_exp(t, n=400):
    t = html_text(t).lstrip(": ").strip()
    if len(t) <= n:
        return t
    cut = t[:n]
    k = max(cut.rfind("।"), cut.rfind(". "), cut.rfind("?"))
    return cut[:k + 1] if k > n * 0.5 else cut[:n - 1] + "…"


def is_html_doc(d):
    name = (getattr(d, "file_name", "") or "").lower()
    return name.endswith((".html", ".htm")) or (getattr(d, "mime_type", "") or "") == "text/html"


def html_to_qs(data):
    """Read quizzes from an exported HTML test page (JS array/object embedded in a <script>).
    Supports {question, options, correct(1-based), solution} tests and this bot's own HTML export.
    Returns (title, [questions])."""
    text = data.decode("utf-8", "replace") if isinstance(data, (bytes, bytearray)) else data
    m = re.search(r"<title[^>]*>(.*?)</title>", text, re.S | re.I)
    title = trunc(html_text(m.group(1)), 100) if m else "HTML Quiz"
    dec = json.JSONDecoder()
    for mm in re.finditer(r"(?:const|let|var)\s+\w+\s*=\s*|window\.\w+\s*=\s*", text):
        i = mm.end()
        if i >= len(text) or text[i] not in "[{":
            continue
        try:
            obj, _ = dec.raw_decode(text, i)
        except ValueError:
            continue
        if isinstance(obj, dict) and isinstance(obj.get("questions"), list):
            title = trunc(str(obj.get("title") or title), 100)
            obj = obj["questions"]
        if not (isinstance(obj, list) and obj and isinstance(obj[0], dict) and "options" in obj[0]):
            continue
        keyed = lambda d: next((d[k] for k in ("question", "q") if k in d), "")
        raw = [d.get("correct", d.get("answer", d.get("ans"))) for d in obj if isinstance(d, dict)]
        base = 0 if any(str(c) == "0" for c in raw) or any("q" in d and "question" not in d for d in obj) else 1
        out = []
        for d in obj:
            try:
                opts = [html_text(o) for o in d["options"]]
                q = _NUM_PREFIX.sub("", html_text(keyed(d)), count=1)
                a = int(d.get("correct", d.get("answer", d.get("ans")))) - base
                e = short_exp(d.get("solution") or d.get("exp") or d.get("explanation") or "")
            except Exception:
                continue
            nq = norm_q({"q": q, "options": opts, "answer": a, "exp": e})
            if nq:
                out.append(nq)
        if out:
            return title, out
    return title, []


async def qs_from_html_doc(d):
    data = bytes(await (await d.get_file()).download_as_bytearray())
    return html_to_qs(data)


def poll_to_q(p):
    if p.type != "quiz" or p.correct_option_id is None:
        return None
    return norm_q({"q": p.question, "options": [o.text for o in p.options],
                   "answer": p.correct_option_id, "exp": p.explanation or ""})


def quiz_to_txt(title, qs):
    lines = [f"# {title}", ""]
    for i, q in enumerate(qs, 1):
        lines.append(f"Q{i}. {q['q']}")
        lines += [f"{LETTERS[k]}) {o}" for k, o in enumerate(q["options"])]
        lines.append(f"Ans: {LETTERS[q['answer']]}")
        if q.get("exp"):
            lines.append(f"Exp: {q['exp']}")
        lines.append("")
    lines.append("— Answer Key —")
    lines.append("  ".join(f"{i}-{LETTERS[q['answer']]}" for i, q in enumerate(qs, 1)))
    return "\n".join(lines)


async def gen_questions(uid, topic, count, difficulty, extra="", mix=False):
    out, tries = [], 0
    mix_txt = ("Use a varied exam-style mix where the topic allows: direct, statement-based (1,2,3 -> which is "
               "correct), true/false, assertion-reason, matching (List-I/List-II with codes), odd-one-out, "
               "ordering, fill-in-the-blank, NOT/EXCEPT. Express each as a self-contained text question with "
               "4 options (use newlines inside \"q\" for statements/lists)."
               if mix else "Keep each question under 280 characters and each option under 90 characters.")
    while len(out) < count and tries < 8:
        tries += 1
        n = min(25, count - len(out))
        seen = "; ".join(trunc(q["q"], 50) for q in out[-15:])
        prompt = (f'Create {n} multiple-choice questions on: "{topic}". Difficulty: {difficulty}. '
                  f"Language: same as the topic (Hindi topic -> Hindi in Devanagari, otherwise English). "
                  f"Each question has exactly 4 options, exactly one correct, and a short explanation "
                  f"(max 150 characters). {mix_txt} {('Extra instruction: ' + extra) if extra else ''}\n"
                  f"Do not repeat these: {seen or 'none'}\n"
                  'Return ONLY a JSON array: [{"q":"...","options":["..","..","..",".."],"answer":0,"exp":".."}] '
                  "where answer is the 0-based index of the correct option.")
        items = parse_json(await gemini(uid, prompt, json_mode=True))
        for it in items:
            q = norm_q(it)
            if q:
                out.append(q)
    if not out:
        raise RuntimeError("Gemini se valid questions nahi mile, dobara try karein.")
    return out[:count]


# ───────────────────────────── quiz db helpers ─────────────────────────────
async def get_quiz(qid):
    return await quizzes.get(str(qid).lower())


async def save_quiz(uid, title, qs, timer=30, negative=0.0):
    qid = new_id()
    while await quizzes.get(qid):
        qid = new_id()
    doc = {"title": title, "owner": uid, "timer": timer, "negative": negative, "questions": qs,
           "attempts": 0, "created": now()}
    await quizzes.put(qid, doc)
    doc["_id"] = qid
    return doc


def quiz_card(q):
    return (f"🕉 <b>॥ {esc(q['title'])} ॥</b>\n{DIVIDER}\n<blockquote>📿 प्रश्न: {len(q['questions'])}\n⏳ समय: {q.get('timer', 30)} सेकंड प्रति प्रश्न\n"
            f"🔱 नेगेटिव: {q.get('negative', 0):g}\n🙏 प्रयास: {q.get('attempts', 0)}</blockquote>\n🪔 आईडी: <code>{q['_id']}</code>")


def card_kb(qid, bu):
    return Kb([[Btn("🪷 अभी खेलें", url=f"https://t.me/{bu}?start={qid}")],
               [Btn("🕉 ग्रुप में खेलें", url=f"https://t.me/{bu}?startgroup={qid}")],
               [Btn("🙏 साझा करें", switch_inline_query=qid)]])


async def owned_quiz(q, qid):
    quiz = await get_quiz(qid)
    if not quiz:
        await q.answer("Quiz nahi mili.", show_alert=True)
        return None
    if quiz["owner"] != q.from_user.id and q.from_user.id != OWNER_ID:
        await q.answer("Ye quiz aapki nahi hai.", show_alert=True)
        return None
    return quiz


# ───────────────────────────── quiz engine ─────────────────────────────
def build_session(quiz, chat_id, starter, timer=None, neg=None, shuffle=False, exam=False, private=False):
    qs = copy.deepcopy(quiz["questions"])
    if shuffle:
        random.shuffle(qs)
        for q in qs:
            order = list(range(len(q["options"])))
            random.shuffle(order)
            q["answer"] = order.index(q["answer"])
            q["options"] = [q["options"][i] for i in order]
    t = max(5, min(300, int(timer or quiz.get("timer", 30))))
    return {"quiz": {k: quiz.get(k) for k in ("_id", "title", "owner")}, "qs": qs, "idx": -1, "timer": t,
            "neg": float(quiz.get("negative", 0) if neg is None else neg), "exam": exam, "private": private,
            "paused": False, "scores": {}, "answered": {}, "poll_map": {}, "wrong": {}, "chat_id": chat_id,
            "starter": starter, "cur_msg": None, "mid": False}


def cancel_jobs(context, name):
    for j in context.job_queue.get_jobs_by_name(name):
        j.schedule_removal()


def schedule_next(context, chat_id, delay):
    cancel_jobs(context, f"quiz:{chat_id}")
    context.job_queue.run_once(advance, delay, data=chat_id, name=f"quiz:{chat_id}")


async def start_quiz(context, chat_id, quiz, starter, **cfg):
    if chat_id in SESSIONS:
        return False
    s = build_session(quiz, chat_id, starter, **cfg)
    s["mid"] = bool((await settings.get(f"chat:{chat_id}") or {}).get("mid"))
    SESSIONS[chat_id] = s
    extra = "\n📝 परीक्षा मोड: सीधे प्रश्न, अंक अंत में" if s["exam"] else ""
    await context.bot.send_message(
        chat_id, f"🕉 <b>॥ श्री गणेशाय नमः ॥</b>\n{DIVIDER}\n🪷 <b>{esc(quiz['title'])}</b>\n<blockquote>📿 प्रश्न: {len(s['qs'])}\n⏳ समय: {s['timer']} सेकंड प्रति प्रश्न\n"
                 f"🔱 नेगेटिव: {fmt(s['neg'])}{extra}</blockquote>\n🪔 <i>5 सेकंड में शुभारंभ… ईश्वर आपकी सहायता करें 🙏</i>")
    schedule_next(context, chat_id, 5)
    return True


async def send_q(bot, chat_id, s, i, q):
    head = f"Q{i + 1}/{len(s['qs'])}. "
    question, options = head + q["q"], [trunc(o, 100) for o in q["options"]]
    if len(question) > 300 or any(len(o) > 100 for o in q["options"]):
        body = "\n".join(f"{LETTERS[k]}) {esc(o)}" for k, o in enumerate(q["options"]))
        await bot.send_message(chat_id, f"📖 <b>{head}</b>{esc(q['q'])}\n\n{body}")
        question = head + "👆 ऊपर के प्रश्न का उत्तर चुनें"
        options = [trunc(f"{LETTERS[k]}) {o}", 100) for k, o in enumerate(q["options"])]
    kw = dict(chat_id=chat_id, question=trunc(question, 300), options=options, is_anonymous=False,
              open_period=s["timer"], question_parse_mode=None)
    if s["exam"]:
        kw["type"] = Poll.REGULAR
    else:
        kw.update(type=Poll.QUIZ, correct_option_id=q["answer"], explanation_parse_mode=None,
                  explanation=trunc(q.get("exp") or "", 200) or None)
    return await bot.send_poll(**kw)


def render_ranking(s, limit=30):
    medals = ["🥇", "🥈", "🥉"]
    ranking = sorted(s["scores"].items(), key=lambda kv: (-kv[1]["score"], -kv[1]["right"]))
    return [f"{medals[r] if r < 3 else str(r + 1) + '.'} {esc(trunc(d['name'], 25))} — <b>{fmt(d['score'])}</b> "
            f"(🪷{d['right']} 🥀{d['wrong']} • {round(100 * d['right'] / max(1, d['right'] + d['wrong']))}%)"
            for r, (_, d) in enumerate(ranking[:limit])]


async def abort_session(context, chat_id, why=""):
    s = SESSIONS.pop(chat_id, None)
    cancel_jobs(context, f"quiz:{chat_id}")
    if s:
        for pid in s["poll_map"]:
            POLL_INDEX.pop(pid, None)
    log.warning("session %s aborted: %s", chat_id, why)


async def advance(context):
    chat_id = context.job.data
    s = SESSIONS.get(chat_id)
    if not s or s["paused"]:
        return
    s["idx"] += 1
    i = s["idx"]
    if i >= len(s["qs"]):
        return await finish_quiz(context, chat_id)
    try:
        if s["mid"] and i and i % 5 == 0 and not s["exam"] and not s["private"] and s["scores"]:
            await context.bot.send_message(chat_id, f"📊 <b>Mid result ({i}/{len(s['qs'])})</b>\n" +
                                           "\n".join(render_ranking(s, 10)))
        if i and i % 10 == 0 and not s["private"]:
            promo = await settings.get(f"promo:{s['quiz'].get('owner')}")
            if promo and promo.get("text"):
                await context.bot.send_message(chat_id, esc(promo["text"]))
        msg = await send_q(context.bot, chat_id, s, i, s["qs"][i])
    except RetryAfter as e:
        s["idx"] -= 1
        return schedule_next(context, chat_id, e.retry_after + 1)
    except Exception as e:
        return await abort_session(context, chat_id, repr(e))
    s["cur_msg"] = msg.message_id
    s["poll_map"][msg.poll.id] = i
    POLL_INDEX[msg.poll.id] = chat_id
    schedule_next(context, chat_id, s["timer"] + 3)


async def add_mistakes(uid, qs):
    d = await mistakes.get(uid) or {"items": []}
    seen = {x["q"] for x in d["items"]}
    for q in qs:
        if q["q"] not in seen:
            d["items"].append({k: q.get(k, "") for k in ("q", "options", "answer", "exp")})
            seen.add(q["q"])
    d["items"] = d["items"][-300:]
    await mistakes.put(uid, d)


async def finish_quiz(context, chat_id, stopped=False):
    s = SESSIONS.pop(chat_id, None)
    if not s:
        return
    cancel_jobs(context, f"quiz:{chat_id}")
    for pid in s["poll_map"]:
        POLL_INDEX.pop(pid, None)
    title, qid = s["quiz"]["title"], s["quiz"]["_id"]
    head = f"🕉 <b>॥ {'क्विज़ रोकी गई' if stopped else 'क्विज़ सम्पन्न'} ॥</b>\n{DIVIDER}\n🪷 <b>{esc(title)}</b>\n📿 प्रश्न: {len(s['qs'])}"
    rows = []
    if not s["scores"]:
        text = head + "\n\n🙏 किसी ने भाग नहीं लिया।"
    else:
        text = (head + f"\n🙏 साधक: {len(s['scores'])}\n\n🏵 <b>विजेता सूची</b>\n<blockquote expandable>" +
                "\n".join(render_ranking(s)) + "</blockquote>")
        top = max(s["scores"].values(), key=lambda d: (d["score"], d["right"]))
        text += f"\n\n🏵 <b>आज के विजेता:</b> {esc(trunc(top['name'], 25))} — बधाई! 🪷\n🙏 <i>सभी साधकों को शुभकामनाएँ — ज्ञान की ज्योति जलती रहे।</i>"
        if qid != "mistakes":
            for uid, d in s["scores"].items():
                aid = f"{qid}:{uid}"
                old = await attempts.get(aid)
                if not old or d["score"] > old["score"]:
                    await attempts.put(aid, {"qid": qid, "uid": uid, "name": d["name"], "score": d["score"],
                                             "right": d["right"], "wrong": d["wrong"], "ts": now()})
            quiz = await get_quiz(qid)
            if quiz:
                quiz["attempts"] = quiz.get("attempts", 0) + len(s["scores"])
                await quizzes.put(qid, {k: v for k, v in quiz.items() if k != "_id"})
        for uid, items in s["wrong"].items():
            await add_mistakes(uid, [s["qs"][i] for i, _ in items])
        if s["wrong"]:
            token = secrets.token_urlsafe(6)
            await reviews.put(token, {"title": title, "ts": now(),
                                      "qs": [{k: q.get(k, "") for k in ("q", "options", "answer", "exp")} for q in s["qs"]],
                                      "wrong": {str(u): [[i, c] for i, c in w] for u, w in s["wrong"].items()}})
            rows.append([Btn("📝 Meri galtiyan dekhein", callback_data=f"wrong_review:{token}")])
    if s["scores"] and qid != "mistakes":
        rows.append([Btn("🔁 Dobara khelein", callback_data=f"play:{qid}" if s["private"] else f"gq_mode:{chat_id}:{qid}:normal")])
    markup = Kb(rows) if rows else None
    parts = chunks(text)
    for n, part in enumerate(parts):
        await context.bot.send_message(chat_id, part, reply_markup=markup if n == len(parts) - 1 else None)


async def poll_answer_cb(update, context):
    pa = update.poll_answer
    chat_id = POLL_INDEX.get(pa.poll_id)
    s = SESSIONS.get(chat_id) if chat_id else None
    if not s or not pa.option_ids or not pa.user:
        return
    i = s["poll_map"].get(pa.poll_id)
    if i is None:
        return
    uid = pa.user.id
    done = s["answered"].setdefault(i, set())
    if uid in done:
        return
    done.add(uid)
    q, chosen = s["qs"][i], pa.option_ids[0]
    d = s["scores"].setdefault(uid, {"name": uname(pa.user), "right": 0, "wrong": 0, "score": 0.0})
    if chosen == q["answer"]:
        d["right"] += 1
        d["score"] += 1
    else:
        d["wrong"] += 1
        d["score"] -= s["neg"]
        s["wrong"].setdefault(uid, []).append((i, chosen))
    # DM (private) quiz: option chunte hi agla question turant aaye, timer ka intezaar nahi
    if s["private"] and i == s["idx"] and not s["paused"]:
        schedule_next(context, chat_id, 1)


# ───────────────────────────── /start, help, menu ─────────────────────────────
def home_kb(bu):
    return Kb([[Btn("🪷 क्विज़ बनाएँ", callback_data="sm:create"), Btn("🪔 AI स्टूडियो", callback_data="sm:studio")],
               [Btn("📿 विज़ुअल नोट्स", callback_data="sm:visual"), Btn("🕉 ग्रुप अरेना", callback_data="sm:arena")],
               [Btn("📚 मेरी क्विज़", callback_data="sm:myquizzes"), Btn("📖 फ़ीचर यात्रा", callback_data="sm:tour")],
               [Btn("➕ ग्रुप में जोड़ें", url=f"https://t.me/{bu}?startgroup=true"), Btn("🙏 सहायता", callback_data="sm:help")]])


def back_kb():
    return Kb([[Btn("🪷 मुख्य पृष्ठ", callback_data="sm:home")]])


BRAND_NAME = os.getenv("BRAND_NAME", "निकुंज श्रीपदम")
BRAND_TAGLINE = os.getenv("BRAND_TAGLINE", "श्रीपदम सदा सहायते")


DIVIDER = "❀ ━━━━━━ ✦ ━━━━━━ ❀"
BHAKTI_FOOT = f"\n\n🪷 <i>॥ {BRAND_TAGLINE} ॥</i>"
_EMOJI_MAP = (("⚠️", "🔱"), ("⚠", "🔱"), ("✅", "🪷"), ("❌", "🥀"), ("🎯", "🕉"), ("🏆", "🏵"), ("📊", "📿"), ("🎉", "🙏"))


def bhakti(text):
    """Har outgoing message ko bhaktimay roop deta hai: devotional emojis + niche mangal-tagline."""
    if not isinstance(text, str) or not text:
        return text
    for a, b in _EMOJI_MAP:
        text = text.replace(a, b)
    if 100 <= len(text) <= 1500 and BRAND_TAGLINE not in text:
        text += BHAKTI_FOOT
    return text


def _wrap_bot_text(name, pos):
    orig = getattr(Bot, name)

    async def w(self, *a, **kw):
        pm = kw.get("parse_mode", "HTML")
        if kw.get("entities") is None and (pm == "HTML" or type(pm).__name__ == "DefaultValue"):
            if "text" in kw:
                kw["text"] = bhakti(kw["text"])
            elif len(a) > pos:
                a = a[:pos] + (bhakti(a[pos]),) + a[pos + 1:]
        return await orig(self, *a, **kw)
    w.__name__ = name
    setattr(Bot, name, w)


_wrap_bot_text("send_message", 1)
_wrap_bot_text("edit_message_text", 0)


SHLOKS = [
    ("कर्मण्येवाधिकारस्ते मा फलेषु कदाचन।", "श्रीमद्भगवद्गीता 2.47"),
    ("योगः कर्मसु कौशलम्।", "श्रीमद्भगवद्गीता 2.50"),
    ("न हि ज्ञानेन सदृशं पवित्रमिह विद्यते।", "श्रीमद्भगवद्गीता 4.38"),
    ("श्रद्धावाँल्लभते ज्ञानं तत्परः संयतेन्द्रियः।", "श्रीमद्भगवद्गीता 4.39"),
    ("उद्यमेन हि सिध्यन्ति कार्याणि न मनोरथैः।", "हितोपदेश"),
    ("विद्या ददाति विनयं विनयाद् याति पात्रताम्।", "हितोपदेश"),
    ("सत्यमेव जयते नानृतम्।", "मुण्डकोपनिषद्"),
    ("तमसो मा ज्योतिर्गमय।", "बृहदारण्यकोपनिषद्"),
]


def greeting():
    h = datetime.now(IST).hour
    return ("🌅 सुप्रभात" if 4 <= h < 12 else "🌞 शुभ दोपहर" if 12 <= h < 16 else "🪔 शुभ संध्या" if 16 <= h < 21 else "🌙 शुभ रात्रि")


def shlok_today():
    t, src = SHLOKS[datetime.now(IST).timetuple().tm_yday % len(SHLOKS)]
    return f"📜 <b>आज का सुविचार</b>\n<blockquote>॥ {t} ॥\n— <i>{src}</i></blockquote>"


def welcome_text(name):
    return _welcome_base(name).replace("@@SHLOK@@", shlok_today())


def _welcome_base(name):
    return (f"🕉 <b>॥ {esc(BRAND_TAGLINE)} ॥</b>\n🪷 <b>{esc(BRAND_NAME)}</b>\n{DIVIDER}\n\n"
            f"🙏 <b>{greeting()}, {esc(name)}!</b>\nज्ञान की साधना में आपका स्वागत है — आपका <b>AI-संचालित क्विज़ और परीक्षा-साथी</b>।\n\n"
            "<blockquote expandable>🪔 <b>साधना के साधन:</b>\n"
            "• 🪷 <b>AI क्विज़ निर्माण:</b> टॉपिक, PDF या फ़ोटो से टेस्ट\n"
            "• 🕉 <b>ग्रुप अरेना:</b> समूह में लाइव प्रतियोगिता\n"
            "• 📿 <b>विज़ुअल नोट्स:</b> स्टिकी नोट्स, हस्तलिखित पन्ने और किताबें\n"
            "• 🪔 <b>स्मार्ट सॉल्वर:</b> सवालों के चरणबद्ध हल\n"
            "• 📄 <b>एक्सपोर्ट:</b> PDF • PPT • HTML क्विज़\n"
            "• 🎬 <b>YouTube नोट्स:</b> वीडियो से PDF नोट्स</blockquote>\n\n"
            "@@SHLOK@@\n\n🙏 <i>नीचे से कोई भी श्रेणी चुनें:</i>")


SECTIONS = {
    "studio": "🪔 <b>AI स्टूडियो</b>\n<blockquote>/aiquiz [topic] — AI quiz\n/aitxt [topic] — text quiz\n/solve — step-by-step solution\n"
              "/extq — image/PDF/HTML se questions\n/search — web search\n/summary — topic summary\n/headlines — news\n"
              "/modelpaper exam — model paper\n/yt2notes link — YouTube notes\n/mistakes • /weakness</blockquote>",
    "visual": "📿 <b>विज़ुअल नोट्स</b>\n<blockquote>/extq — kisi JPG/PNG/PDF/HTML par reply karke questions nikalein\n"
              "/html id — offline HTML quiz\n/pdf id — printable PDF\n/ppt id — PowerPoint</blockquote>",
    "arena": "🕉 <b>ग्रुप अरेना</b>\n<blockquote>Group me <code>/start id</code> — quiz shuru\n/pause /resume /finish\n/fast [n] /slow [n]\n"
             "/midresult on|off\n/schedule id HH:MM (IST)\n/leaderboard id</blockquote>",
    "tour": "📖 <b>फ़ीचर यात्रा</b>\n<blockquote>1️⃣ /create se quiz banayein\n2️⃣ /post id se card share karein\n"
            "3️⃣ Group me /start id se live battle\n4️⃣ /leaderboard, /mistakes, /weakness se progress track karein\n"
            "5️⃣ /aiquiz aur /solve se AI help lein</blockquote>",
}


async def begin_private(update, context, quiz, timer=None):
    uid = update.effective_user.id
    ok = await start_quiz(context, uid, quiz, uid, timer=timer, private=True)
    if not ok:
        await context.bot.send_message(uid, "⚠️ Aapka ek quiz pehle se chal raha hai. Rokne ke liye /stop.")


@cmd("start")
async def start_cmd(update, context):
    chat, u = update.effective_chat, update.effective_user
    arg = context.args[0] if context.args else ""
    if arg.startswith("wronggc_"):
        return await send_review(context.bot, u.id, arg[8:])
    if arg.startswith("poll_"):
        parts = arg.split("_")
        quiz = await get_quiz(parts[1]) if len(parts) > 1 else None
        if not quiz:
            return await say(update, "❌ Quiz nahi mili.")
        sec = int(parts[2]) if len(parts) > 2 and parts[2].isdigit() else None
        return await begin_private(update, context, quiz, sec)
    if arg:
        quiz = await get_quiz(arg)
        if quiz:
            if chat.type == ChatType.PRIVATE:
                return await say(update, quiz_card(quiz),
                                 reply_markup=Kb([[Btn("▶️ Start Quiz", callback_data=f"play:{quiz['_id']}")]]))
            return await say(update, quiz_card(quiz) + "\n\nQuiz kaise shuru karein?", reply_markup=Kb([[
                Btn("▶️ Start Quiz", callback_data=f"gq_mode:{chat.id}:{quiz['_id']}:normal"),
                Btn("⚙️ Custom Settings", callback_data=f"gq_mode:{chat.id}:{quiz['_id']}:custom")]]))
    await say(update, welcome_text(u.first_name), reply_markup=home_kb(context.bot.username))


@cb(r"^play:")
async def play_cb(update, context):
    q = update.callback_query
    quiz = await get_quiz(q.data.split(":")[1])
    await q.answer()
    if quiz:
        await begin_private(update, context, quiz)


@cmd("take")
async def take_cmd(update, context):
    if update.effective_chat.type != ChatType.PRIVATE:
        return await say(update, "🔒 /take sirf private chat me chalta hai.")
    quiz = await get_quiz(context.args[0]) if context.args else None
    if not quiz:
        return await say(update, "Usage: <code>/take quiz_id</code>")
    await begin_private(update, context, quiz)


HELP = {
    "en": ["<b>📚 Quiz basics</b>\n<blockquote>/create — build a quiz (text, forwarded quiz polls or .txt)\n/done — finish creating\n"
           "/myquizzes, /manage — your quizzes\n/edit [id] — edit title, timer, negative marks, questions\n/post id — share card\n"
           "/take id — play in DM\n/leaderboard id\n/html id — offline HTML quiz\n/pdf id — quiz as PDF\n/ppt id — quiz as PowerPoint\n/aiverify id — AI answer check\n/cancel</blockquote>",
           "<b>👥 Group</b>\n<blockquote>/start id (in group) — start quiz\n/pause /resume /finish\n/fast [n] /slow [n] — timer\n"
           "/midresult on|off\n/schedule id HH:MM (IST)\n/listschedule /rmschedule id\n/set_promo text</blockquote>",
           "<b>🤖 AI &amp; study</b>\n<blockquote>/setaikey KEY (private)\n/aiquiz [topic]\n/aitxt [topic]\n/solve\n/extq\n/search\n"
           "/summary\n/headlines\n/modelpaper exam\n/yt2notes link — YouTube notes\n/mistakes\n/weakness\n/poll (reply to a quiz poll)</blockquote>"],
    "hi": ["<b>📚 Basics</b>\n<blockquote>/create — quiz banayein (text, forward quiz poll ya .txt)\n/done — creation khatam\n"
           "/myquizzes, /manage — aapki quizzes\n/edit [id] — title, timer, negative marks, questions edit\n/post id — card share\n"
           "/take id — DM me khelein\n/leaderboard id\n/html id — offline HTML quiz\n/pdf id — quiz ka PDF\n/ppt id — quiz ka PowerPoint\n/aiverify id — AI se answers check\n/cancel</blockquote>",
           "<b>👥 Group</b>\n<blockquote>Group me <code>/start id</code> — quiz shuru\n/pause /resume /finish\n/fast [n] /slow [n]\n"
           "/midresult on|off\n/schedule id HH:MM (IST)\n/listschedule /rmschedule id\n/set_promo text</blockquote>",
           "<b>🤖 AI aur study</b>\n<blockquote>/setaikey KEY (private)\n/aiquiz [topic]\n/aitxt [topic]\n/solve\n/extq\n/search\n"
           "/summary\n/headlines\n/modelpaper exam\n/yt2notes link — YouTube se notes\n/mistakes\n/weakness\n/poll (quiz poll par reply)</blockquote>"]}


def help_view(lang, page):
    pages = HELP[lang]
    page = max(0, min(page, len(pages) - 1))
    nav = [Btn("⬅️", callback_data=f"uh:{lang}:{page - 1}") if page else Btn("·", callback_data="noop"),
           Btn(f"{page + 1}/{len(pages)}", callback_data="noop"),
           Btn("➡️", callback_data=f"uh:{lang}:{page + 1}") if page < len(pages) - 1 else Btn("·", callback_data="noop")]
    other = "hi" if lang == "en" else "en"
    return pages[page], Kb([nav, [Btn("🇮🇳 हिंदी" if lang == "en" else "🇬🇧 English", callback_data=f"uh:{other}:{page}")]])


@cmd("help")
async def help_cmd(update, context):
    t, kb = help_view("hi", 0)
    await say(update, t, reply_markup=kb)


@cb(r"^uh:")
async def user_help_cb(update, context):
    q = update.callback_query
    _, lang, page = q.data.split(":")
    t, kb = help_view(lang, int(page))
    await q.answer()
    await q.edit_message_text(t, reply_markup=kb)


@cb(r"^sm:")
async def start_menu_cb(update, context):
    q = update.callback_query
    act = q.data.split(":")[1]
    await q.answer()
    if act == "myquizzes":
        await myquizzes_cmd(update, context)
    elif act == "create":
        await create_cmd(update, context)
    elif act == "ai":
        await aiquiz_cmd(update, context)
    elif act == "yt":
        await q.message.reply_text("🎬 <b>YouTube → Notes</b>\n<blockquote>/yt2notes &lt;youtube link&gt; [hindi|english]</blockquote>")
    elif act == "help":
        t, kb = help_view("hi", 0)
        await q.message.reply_text(t, reply_markup=kb)
    elif act in SECTIONS:
        try:
            await q.edit_message_text(SECTIONS[act], reply_markup=back_kb())
        except BadRequest:
            pass
    elif act == "home":
        try:
            await q.edit_message_text(welcome_text(q.from_user.first_name), reply_markup=home_kb(context.bot.username))
        except BadRequest:
            pass


@cb(r"^noop$")
async def noop_cb(update, context):
    await update.callback_query.answer()


@cmd("cancel")
async def cancel_cmd(update, context):
    had = context.user_data.pop("flow", None)
    await say(update, "✅ Cancel ho gaya." if had else "Koi pending kaam nahi hai. (Chal rahe quiz /stop se rukte hain.)")


# ───────────────────────────── create / edit flows ─────────────────────────────
Q_HELP = ("Questions bhejein (kai bar bhej sakte hain):\n"
          "• Forwarded <b>quiz poll</b>\n• Ya text:\n<pre>Q1. Bharat ki rajdhani?\nA) Mumbai\nB) Delhi\nC) Pune\nD) Goa\n"
          "Ans: B\nExp: optional</pre>\n• Ya .txt file (isi format me, questions ke beech blank line)\n\nKhatam hone par /done")


@cmd("create")
async def create_cmd(update, context):
    if update.effective_chat.type != ChatType.PRIVATE:
        return await say(update, "🔱 कृपया /create निजी चैट (private chat) में करें। 🙏")
    context.user_data["flow"] = {"name": "create", "step": "title", "qs": []}
    await say(update, "🪷 <b>॥ नई क्विज़ ॥</b>\n" + DIVIDER + "\n🙏 क्विज़ का <b>शीर्षक (title)</b> भेजें। <i>(/cancel)</i>")


@cmd("no_images")
async def no_images_cmd(update, context):
    await say(update, "ℹ️ Is version me image attach nahi hota — text/poll questions bhejein, phir /done.")


async def collect_step(update, context, flow):
    m = update.effective_message
    if flow["name"] == "create" and flow["step"] == "title":
        if not m.text:
            return
        flow["title"], flow["step"] = trunc(m.text.strip(), 100), "timer"
        return await m.reply_text("⏱ Har question ka time (seconds, 5–300)? Number bhejein ya <code>skip</code> (30).")
    if flow["name"] == "create" and flow["step"] == "timer":
        t = (m.text or "").strip().lower()
        if t == "skip":
            flow["timer"] = 30
        elif t.isdigit() and 5 <= int(t) <= 300:
            flow["timer"] = int(t)
        else:
            return await m.reply_text("5 se 300 ke beech number ya <code>skip</code> bhejein.")
        flow["step"] = "qs"
        return await m.reply_text(Q_HELP)
    new = []
    if m.poll:
        q = poll_to_q(m.poll)
        new = [q] if q else []
    elif m.document:
        d = m.document
        if (d.file_size or 0) > (15 if is_html_doc(d) else 5) * 1024 * 1024:
            return await m.reply_text("❌ File bahut badi hai.")
        if is_html_doc(d):
            _, new = await qs_from_html_doc(d)
        else:
            data = bytes(await (await d.get_file()).download_as_bytearray())
            new = parse_questions(data.decode("utf-8", "replace"))
    elif m.text:
        new = parse_questions(m.text)
    if not new:
        return await m.reply_text("❌ Koi valid question nahi mila. Format ke liye upar wala example dekhein "
                                  "(Ans: line zaroori hai). Forwarded poll quiz-type hona chahiye.")
    flow["qs"] = (flow["qs"] + new)[:500]
    await m.reply_text(f"✅ {len(new)} question add • total <b>{len(flow['qs'])}</b>\nAur bhejein ya /done")


@cmd("done")
async def done_cmd(update, context):
    flow = context.user_data.get("flow")
    if not flow or flow["name"] not in ("create", "edit_addq") or flow.get("step") != "qs":
        return await say(update, "Koi active /create nahi hai.")
    if not flow["qs"]:
        return await say(update, "Pehle kam se kam 1 question bhejein.")
    uid = update.effective_user.id
    context.user_data.pop("flow")
    if flow["name"] == "create":
        quiz = await save_quiz(uid, flow["title"], flow["qs"], flow["timer"])
        await say(update, "✅ <b>Quiz ban gayi!</b>\n\n" + quiz_card(quiz), reply_markup=card_kb(quiz["_id"], context.bot.username))
    else:
        quiz = await get_quiz(flow["qid"])
        quiz["questions"] += flow["qs"]
        await quizzes.put(quiz["_id"], {k: v for k, v in quiz.items() if k != "_id"})
        await say(update, f"✅ {len(flow['qs'])} question jod diye. Total {len(quiz['questions'])}.")


def edit_kb(qid):
    return Kb([[Btn("✏️ Title", callback_data=f"edit_quiz:title:{qid}"), Btn("⏱ Timer", callback_data=f"edit_quiz:timer:{qid}")],
               [Btn("➖ Negative", callback_data=f"edit_quiz:neg:{qid}"), Btn("🗑 Delete Q", callback_data=f"edit_quiz:delq:{qid}")],
               [Btn("➕ Add questions", callback_data=f"edit_quiz:addq:{qid}"), Btn("👁 Preview", callback_data=f"edit_quiz:view:{qid}")],
               [Btn("🧠 AI Verify", callback_data=f"edit_quiz:verify:{qid}")],
               [Btn("✖️ Close", callback_data=f"edit_quiz:close:{qid}")]])


async def open_edit(update, context, qid):
    quiz = await get_quiz(qid)
    uid = update.effective_user.id
    if not quiz:
        return await say(update, "❌ Quiz nahi mili.")
    if quiz["owner"] != uid and uid != OWNER_ID:
        return await say(update, "🔒 Ye quiz aapki nahi hai.")
    await context.bot.send_message(update.effective_chat.id, "✏️ <b>Edit</b>\n" + quiz_card(quiz), reply_markup=edit_kb(quiz["_id"]))


@cmd("edit")
async def edit_cmd(update, context):
    if context.args:
        return await open_edit(update, context, context.args[0])
    text, kb = await render_quiz_list(update.effective_user.id, 0, "editpick_page", "editpick:open:", "Edit karne ke liye quiz chunein")
    await say(update, text, reply_markup=kb)


@cb(r"^editpick:open:")
async def edit_picker_open_cb(update, context):
    await update.callback_query.answer()
    await open_edit(update, context, update.callback_query.data.split(":")[2])


@cb(r"^edit_quiz:")
async def edit_cb(update, context):
    q = update.callback_query
    _, act, qid = q.data.split(":")
    quiz = await owned_quiz(q, qid)
    if not quiz:
        return
    await q.answer()
    prompts = {"title": "Naya <b>title</b> bhejein:", "timer": "Naya timer (5–300 sec) bhejein:",
               "neg": "Negative marks per wrong answer bhejein (0 se 5, e.g. <code>0.25</code>):",
               "delq": f"Delete karne wale question ka number bhejein (1–{len(quiz['questions'])}):"}
    if act in prompts:
        context.user_data["flow"] = {"name": "edit", "field": act, "qid": qid}
        await q.message.reply_text(prompts[act], reply_markup=ForceReply(selective=True) if q.message.chat.type != ChatType.PRIVATE else None)
    elif act == "addq":
        context.user_data["flow"] = {"name": "edit_addq", "step": "qs", "qid": qid, "qs": []}
        await q.message.reply_text(Q_HELP)
    elif act == "view":
        lines = [f"<b>{i}.</b> {esc(trunc(x['q'], 90))}" for i, x in enumerate(quiz["questions"][:40], 1)]
        more = f"\n… +{len(quiz['questions']) - 40} aur" if len(quiz["questions"]) > 40 else ""
        await q.message.reply_text(f"👁 <b>{esc(quiz['title'])}</b>\n\n" + "\n".join(lines) + more)
    elif act == "verify":
        await run_verify(context, q.from_user.id, q.message.chat.id, quiz)
    elif act == "close":
        try:
            await q.message.delete()
        except TelegramError:
            pass


async def edit_value(update, context, flow):
    m = update.effective_message
    t = (m.text or "").strip()
    quiz = await get_quiz(flow["qid"])
    if not quiz or not t:
        return
    f, ok = flow["field"], True
    try:
        if f == "title":
            quiz["title"] = trunc(t, 100)
        elif f == "timer":
            v = int(t)
            assert 5 <= v <= 300
            quiz["timer"] = v
        elif f == "neg":
            v = float(t.replace(",", "."))
            assert 0 <= v <= 5
            quiz["negative"] = v
        elif f == "delq":
            v = int(t)
            assert 1 <= v <= len(quiz["questions"]) and len(quiz["questions"]) > 1
            quiz["questions"].pop(v - 1)
    except (ValueError, AssertionError):
        ok = False
    if not ok:
        return await m.reply_text("❌ Galat value. Dobara bhejein ya /cancel.")
    context.user_data.pop("flow")
    await quizzes.put(quiz["_id"], {k: v for k, v in quiz.items() if k != "_id"})
    await m.reply_text("✅ Update ho gaya.\n" + quiz_card(quiz), reply_markup=edit_kb(quiz["_id"]))


# ───────────────────────────── my quizzes / manage ─────────────────────────────
def pager(prefix, page, pages):
    rows = [[Btn("⬅️", callback_data=f"{prefix}:{page - 1}") if page else Btn("·", callback_data="noop"),
             Btn(f"{page + 1}/{pages}", callback_data="noop"),
             Btn("➡️", callback_data=f"{prefix}:{page + 1}") if page < pages - 1 else Btn("·", callback_data="noop")]]
    if pages > 3:
        jump = []
        if page > 0:
            jump.append(Btn("⏮", callback_data=f"{prefix}:0"))
        if page >= 10:
            jump.append(Btn("« 10", callback_data=f"{prefix}:{page - 10}"))
        if page + 10 < pages:
            jump.append(Btn("10 »", callback_data=f"{prefix}:{page + 10}"))
        if page < pages - 1:
            jump.append(Btn("⏭", callback_data=f"{prefix}:{pages - 1}"))
        if jump:
            rows.append(jump)
    return rows


async def render_quiz_list(uid, page, prefix, item_cb, heading):
    mine = await quizzes.find({"owner": uid}, sort=("created", -1))
    if not mine:
        return "📭 Aapne abhi koi quiz nahi banayi. /create", None
    pages = (len(mine) + PAGE - 1) // PAGE
    page = max(0, min(page, pages - 1))
    rows = [[Btn(f"📝 {trunc(x['title'], 30)} · {len(x['questions'])}Q · {x.get('timer', 30)}s", callback_data=f"{item_cb}{x['_id']}")]
            for x in mine[page * PAGE:(page + 1) * PAGE]]
    return f"📚 <b>{heading}</b> ({len(mine)})", Kb(rows + (pager(prefix, page, pages) if pages > 1 else []))


@cmd("myquizzes")
async def myquizzes_cmd(update, context):
    text, kb = await render_quiz_list(update.effective_user.id, 0, "myquizzes_page", "viewquiz:", "Meri quizzes")
    await update.effective_message.reply_text(text, reply_markup=kb)


@cmd("manage")
async def manage_cmd(update, context):
    text, kb = await render_quiz_list(update.effective_user.id, 0, "manage_page", "viewquiz:", "Manage — quiz chunein")
    await update.effective_message.reply_text(text, reply_markup=kb)


@cb(r"^(myquizzes_page|manage_page|editpick_page):\d+$")
async def page_cb(update, context):
    q = update.callback_query
    prefix, page = q.data.split(":")
    cfg = {"myquizzes_page": ("viewquiz:", "Meri quizzes"), "manage_page": ("viewquiz:", "Manage — quiz chunein"),
           "editpick_page": ("editpick:open:", "Edit karne ke liye quiz chunein")}[prefix]
    text, kb = await render_quiz_list(q.from_user.id, int(page), prefix, cfg[0], cfg[1])
    await q.answer()
    await q.edit_message_text(text, reply_markup=kb)


@cb(r"^viewquiz:")
async def view_quiz_cb(update, context):
    q = update.callback_query
    quiz = await owned_quiz(q, q.data.split(":")[1])
    if not quiz:
        return
    qid = quiz["_id"]
    await q.answer()
    await q.edit_message_text(quiz_card(quiz) + f"\n👥 Attempts: {quiz.get('attempts', 0)}", reply_markup=Kb([
        [Btn("📊 Stats", callback_data=f"statsquiz:{qid}"), Btn("📤 Export", callback_data=f"exportquiz:{qid}")],
        [Btn("📮 Post", callback_data=f"postcard:{qid}"), Btn("✏️ Edit", callback_data=f"editpick:open:{qid}")],
        [Btn("🗑 Delete", callback_data=f"deletequiz:{qid}")]]))


@cb(r"^statsquiz:")
async def stats_quiz_cb(update, context):
    q = update.callback_query
    quiz = await owned_quiz(q, q.data.split(":")[1])
    if not quiz:
        return
    rows = await attempts.find({"qid": quiz["_id"]}, sort=("score", -1))
    await q.answer()
    avg = sum(r["score"] for r in rows) / len(rows) if rows else 0
    top = "\n".join(f"{n}. {esc(trunc(r['name'], 22))} — {fmt(r['score'])}" for n, r in enumerate(rows[:5], 1)) or "—"
    await q.message.reply_text(f"📊 <b>{esc(quiz['title'])}</b>\n👥 Players: {len(rows)} • Attempts: {quiz.get('attempts', 0)}\n"
                               f"📈 Avg best score: {fmt(avg)}\n\n🏆 Top 5\n{top}")


@cb(r"^deletequiz:")
async def delete_quiz_cb(update, context):
    q = update.callback_query
    parts = q.data.split(":")
    quiz = await owned_quiz(q, parts[1])
    if not quiz:
        return
    if len(parts) == 3:
        await quizzes.delete(quiz["_id"])
        await attempts.delete_many({"qid": quiz["_id"]})
        await q.answer("🗑 Delete ho gayi")
        return await q.edit_message_text(f"🗑 <b>{esc(quiz['title'])}</b> delete ho gayi.")
    await q.answer()
    await q.edit_message_text(f"⚠️ <b>{esc(quiz['title'])}</b> pakka delete karein?", reply_markup=Kb([[
        Btn("✅ Haan, delete", callback_data=f"deletequiz:{quiz['_id']}:y"), Btn("↩️ Wapas", callback_data=f"viewquiz:{quiz['_id']}")]]))


@cb(r"^exportquiz:")
async def export_quiz_cb(update, context):
    q = update.callback_query
    quiz = await owned_quiz(q, q.data.split(":")[1])
    if not quiz:
        return
    await q.answer()
    await q.message.reply_text("📤 Export format chunein:", reply_markup=Kb([[
        Btn("📄 TXT", callback_data=f"exp:txt:{quiz['_id']}"), Btn("🌐 HTML", callback_data=f"exp:html:{quiz['_id']}")],
        [Btn("📕 PDF + answers", callback_data=f"pdf:ans:{quiz['_id']}"), Btn("📝 PDF paper", callback_data=f"pdf:paper:{quiz['_id']}")],
        [Btn("📊 PPT", callback_data=f"ppt:ans:{quiz['_id']}")]]))


HTML_TMPL = r"""<!doctype html><html lang="hi"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>__TITLE__</title><style>body{font-family:system-ui,sans-serif;background:#f4f6fb;margin:0;padding:16px}
.card{max-width:640px;margin:auto;background:#fff;border-radius:16px;padding:20px;box-shadow:0 2px 12px #0001}
.opt{display:block;width:100%;text-align:left;margin:8px 0;padding:12px;border:1px solid #cbd5e1;border-radius:10px;background:#fff;font-size:16px;cursor:pointer}
.ok{background:#bbf7d0;border-color:#16a34a}.bad{background:#fecaca;border-color:#dc2626}
button.n{margin-top:12px;padding:10px 18px;border:0;border-radius:10px;background:#2563eb;color:#fff;font-size:16px}
#e{margin-top:10px;color:#475569}</style></head><body><div id="app"></div><script>
const Q=__DATA__;let i=0,s=0,w=0,done=false;const app=document.getElementById('app');
function show(){if(i>=Q.questions.length){const sc=s-w*Q.negative;app.innerHTML='<div class=card><h2>🏁 Result</h2><p>✅ '+s+' &nbsp; ❌ '+w+'</p><h1>'+(Math.round(sc*100)/100)+' / '+Q.questions.length+'</h1><button class=n onclick="i=0;s=0;w=0;show()">Restart</button></div>';return}
const q=Q.questions[i];done=false;app.innerHTML='<div class=card><small></small><h3></h3><div id=o></div><div id=e></div><button class=n id=n style="display:none" onclick="i++;show()">Next ➡️</button></div>';
app.querySelector('small').textContent=Q.title+' • Q'+(i+1)+'/'+Q.questions.length;app.querySelector('h3').textContent=q.q;
const o=document.getElementById('o');q.options.forEach((t,k)=>{const b=document.createElement('button');b.className='opt';b.textContent=String.fromCharCode(65+k)+') '+t;b.onclick=()=>pick(k,b);o.appendChild(b)})}
function pick(k,b){if(done)return;done=true;const q=Q.questions[i];document.querySelectorAll('.opt')[q.answer].classList.add('ok');
if(k===q.answer)s++;else{w++;b.classList.add('bad')}if(q.exp)document.getElementById('e').textContent='💡 '+q.exp;document.getElementById('n').style.display='block'}
show();</script></body></html>"""


def quiz_to_html(quiz):
    quiz = clean_quiz(quiz)
    data = json.dumps({"title": quiz["title"], "negative": quiz.get("negative", 0), "questions": quiz["questions"]},
                      ensure_ascii=False).replace("</", "<\\/")
    return HTML_TMPL.replace("__TITLE__", esc(quiz["title"])).replace("__DATA__", data)


async def send_export(bot, chat_id, quiz, fmt_):
    if fmt_ == "txt":
        data, name = quiz_to_txt(quiz["title"], quiz["questions"]), f"{quiz['_id']}.txt"
    else:
        data, name = quiz_to_html(quiz), f"{quiz['_id']}.html"
    await bot.send_document(chat_id, io.BytesIO(data.encode("utf-8")), filename=name, caption=esc(quiz["title"]))


@cb(r"^exp:")
async def exp_cb(update, context):
    q = update.callback_query
    _, f, qid = q.data.split(":")
    quiz = await owned_quiz(q, qid)
    if quiz:
        await q.answer()
        await send_export(context.bot, q.message.chat.id, quiz, f)


@cmd("html")
async def html_cmd(update, context):
    quiz = await get_quiz(context.args[0]) if context.args else None
    if not quiz:
        return await say(update, "Usage: <code>/html quiz_id</code>")
    if quiz["owner"] != update.effective_user.id and update.effective_user.id != OWNER_ID:
        return await say(update, "🔒 Sirf quiz creator.")
    await send_export(context.bot, update.effective_chat.id, quiz, "html")


@cb(r"^postcard:")
async def postcard_cb(update, context):
    q = update.callback_query
    quiz = await get_quiz(q.data.split(":")[1])
    await q.answer()
    if quiz:
        await context.bot.send_message(q.message.chat.id, quiz_card(quiz), reply_markup=card_kb(quiz["_id"], context.bot.username))


@cmd("post")
async def post_cmd(update, context):
    quiz = await get_quiz(context.args[0]) if context.args else None
    if not quiz:
        return await say(update, "Usage: <code>/post quiz_id</code>")
    await say(update, quiz_card(quiz), reply_markup=card_kb(quiz["_id"], context.bot.username))


@cmd("leaderboard")
async def leaderboard_cmd(update, context):
    quiz = await get_quiz(context.args[0]) if context.args else None
    if not quiz:
        return await say(update, "Usage: <code>/leaderboard quiz_id</code>")
    rows = await attempts.find({"qid": quiz["_id"]}, sort=("score", -1), limit=30)
    medals = ["🥇", "🥈", "🥉"]
    body = "\n".join(f"{medals[n] if n < 3 else str(n + 1) + '.'} {esc(trunc(r['name'], 25))} — <b>{fmt(r['score'])}</b> (✅{r['right']} ❌{r['wrong']})"
                     for n, r in enumerate(rows)) or "Abhi koi attempt nahi."
    await say(update, f"🏵 <b>॥ {esc(quiz['title'])} ॥</b> — शीर्ष 30\n{DIVIDER}\n<blockquote expandable>{body}</blockquote>")


@cmd("set_promo")
async def set_promo_cmd(update, context):
    uid, text = update.effective_user.id, " ".join(context.args).strip()
    if not text:
        cur = await settings.get(f"promo:{uid}")
        return await say(update, f"Current promo: {esc(cur['text']) if cur else '—'}\nUsage: <code>/set_promo text</code> (hatane ke liye <code>off</code>)")
    if text.lower() == "off":
        await settings.delete(f"promo:{uid}")
        return await say(update, "✅ Promo hata diya.")
    await settings.put(f"promo:{uid}", {"text": trunc(text, 500)})
    await say(update, "✅ Promo set. Aapki quizzes ke group sessions me har 10 questions par dikhega.")


@cmd("set_password")
async def set_password_cmd(update, context):
    if not context.args:
        return await say(update, "Usage: <code>/set_password pwd</code>")
    salt = secrets.token_hex(8)
    h = hashlib.sha256((salt + context.args[0]).encode()).hexdigest()
    await creators.put(update.effective_user.id, {"salt": salt, "hash": h, "ts": now()})
    try:
        await update.effective_message.delete()
    except TelegramError:
        pass
    await context.bot.send_message(update.effective_user.id, "✅ Password set (message delete kar diya gaya).")


# ───────────────────────────── group modes / controls ─────────────────────────────
GCFG = [("sh", "🔀 Questions &amp; options shuffle karein?", [("✅ Yes", "1"), ("❌ No", "0")]),
        ("tm", "⏱ Har question ka time?", [(f"{t}s", str(t)) for t in (10, 15, 20, 30, 45, 60, 90)]),
        ("ng", "➖ Negative marking?", [(x, x) for x in ("0", "0.25", "0.33", "0.5", "1")]),
        ("ex", "📝 Exam mode? (plain polls, score sirf end me)", [("✅ Yes", "1"), ("❌ No", "0")])]


def gcfg_kb(chat_id, qid, step):
    btns = [Btn(l, callback_data=f"gq_cfg:{chat_id}:{qid}:{GCFG[step][0]}:{v}") for l, v in GCFG[step][2]]
    return Kb([btns[i:i + 4] for i in range(0, len(btns), 4)])


async def can_run(context, chat_id, uid, quiz):
    return quiz["owner"] == uid or await user_is_admin(context, chat_id, uid)


@cb(r"^gq_mode:")
async def group_mode_cb(update, context):
    q = update.callback_query
    _, chat_id, qid, mode = q.data.split(":")
    chat_id, quiz = int(chat_id), await get_quiz(qid)
    if not quiz:
        return await q.answer("Quiz nahi mili", show_alert=True)
    if not await can_run(context, chat_id, q.from_user.id, quiz):
        return await q.answer("Sirf group admin ya quiz creator start kar sakta hai.", show_alert=True)
    await q.answer()
    if mode == "normal":
        if not await start_quiz(context, chat_id, quiz, q.from_user.id):
            return await context.bot.send_message(chat_id, "⚠️ Is chat me quiz pehle se chal raha hai.")
        try:
            await q.message.delete()
        except TelegramError:
            pass
    else:
        context.bot_data.setdefault("gcfg", {})[(chat_id, qid)] = {}
        await q.edit_message_text(GCFG[0][1], reply_markup=gcfg_kb(chat_id, qid, 0))


@cb(r"^gq_cfg:")
async def group_custom_config_cb(update, context):
    q = update.callback_query
    _, chat_id, qid, step, val = q.data.split(":")
    chat_id, quiz = int(chat_id), await get_quiz(qid)
    if not quiz or not await can_run(context, chat_id, q.from_user.id, quiz):
        return await q.answer("Allowed nahi.", show_alert=True)
    await q.answer()
    cfg = context.bot_data.setdefault("gcfg", {}).setdefault((chat_id, qid), {})
    cfg[step] = val
    order = [s[0] for s in GCFG]
    nxt = order.index(step) + 1
    if nxt < len(GCFG):
        return await q.edit_message_text(GCFG[nxt][1], reply_markup=gcfg_kb(chat_id, qid, nxt))
    context.bot_data["gcfg"].pop((chat_id, qid), None)
    ok = await start_quiz(context, chat_id, quiz, q.from_user.id, shuffle=cfg.get("sh") == "1",
                          timer=int(cfg.get("tm", quiz.get("timer", 30))), neg=float(cfg.get("ng", quiz.get("negative", 0))),
                          exam=cfg.get("ex") == "1")
    try:
        if ok:
            await q.message.delete()
        else:
            await q.edit_message_text("⚠️ Is chat me quiz pehle se chal raha hai.")
    except TelegramError:
        pass


@cmd("pause")
async def pause_cmd(update, context):
    if not await need_admin(update, context):
        return
    s = SESSIONS.get(update.effective_chat.id)
    if not s:
        return await say(update, "Koi quiz nahi chal raha.")
    if s["paused"]:
        return await say(update, "Pehle se paused hai.")
    s["paused"] = True
    cancel_jobs(context, f"quiz:{update.effective_chat.id}")
    if s["cur_msg"]:
        try:
            await context.bot.stop_poll(update.effective_chat.id, s["cur_msg"])
        except TelegramError:
            pass
    await say(update, "⏸ Quiz paused. Chalane ke liye /resume (current question dobara aayega).")


@cmd("resume")
async def resume_cmd(update, context):
    if not await need_admin(update, context):
        return
    cid = update.effective_chat.id
    s = SESSIONS.get(cid)
    if not s or not s["paused"]:
        return await say(update, "Koi paused quiz nahi hai.")
    s["paused"] = False
    s["idx"] = max(-1, s["idx"] - 1)
    schedule_next(context, cid, 2)
    await say(update, "▶️ Resume ho raha hai…")


async def finish_cmd(update, context):
    if not await need_admin(update, context):
        return
    cid = update.effective_chat.id
    if cid not in SESSIONS:
        return await say(update, "Koi quiz nahi chal raha.")
    await finish_quiz(context, cid, stopped=True)


HANDLERS.append(CommandHandler(["finish", "stop", "end"], finish_cmd))


@cmd("stoppoll")
async def stoppoll_cmd(update, context):
    if not await need_admin(update, context):
        return
    cid = update.effective_chat.id
    if cid not in SESSIONS:
        return await say(update, "Koi poll sequence nahi chal raha.")
    await abort_session(context, cid, "stoppoll")
    await say(update, "⏹ Poll sequence band (results save nahi hue).")


async def adjust_timer(update, context, sign):
    s = SESSIONS.get(update.effective_chat.id)
    if not s:
        return await say(update, "Koi quiz nahi chal raha.")
    n = int(context.args[0]) if context.args and context.args[0].isdigit() else 3
    s["timer"] = max(5, min(300, s["timer"] + sign * max(1, min(10, n))))
    autodelete(context, await say(update, f"{'⏩' if sign < 0 else '🐢'} Timer ab <b>{s['timer']}s</b> (agle question se)."))


@cmd("fast")
async def fast_cmd(update, context):
    await adjust_timer(update, context, -1)


@cmd("slow")
async def slow_cmd(update, context):
    await adjust_timer(update, context, +1)


@cmd("midresult")
async def midresult_cmd(update, context):
    arg = (context.args[0].lower() if context.args else "")
    if arg not in ("on", "off"):
        return await say(update, "Usage: <code>/midresult on|off</code>")
    cid = update.effective_chat.id
    d = await settings.get(f"chat:{cid}") or {}
    d["mid"] = arg == "on"
    await settings.put(f"chat:{cid}", d)
    if cid in SESSIONS:
        SESSIONS[cid]["mid"] = d["mid"]
    await say(update, f"📊 Mid results: <b>{arg.upper()}</b>")


async def send_review(bot, uid, token):
    r = await reviews.get(token)
    items = (r or {}).get("wrong", {}).get(str(uid))
    if not items:
        return await bot.send_message(uid, "Is quiz me aapki koi galat answer record nahi mili (ya review expire ho gaya).")
    cur = f"❌ <b>Wrong answers — {esc(r['title'])}</b> ({len(items)})\n"
    for i, c in items:
        q = r["qs"][i]
        b = (f"<b>{i + 1}.</b> {esc(trunc(q['q'], 250))}\n❌ {LETTERS[c]}) {esc(trunc(q['options'][c], 80))}\n"
             f"✅ {LETTERS[q['answer']]}) {esc(trunc(q['options'][q['answer']], 80))}")
        if q.get("exp"):
            b += f"\n💡 <i>{esc(trunc(q['exp'], 150))}</i>"
        b = f"<blockquote>{b}</blockquote>"
        if len(cur) + len(b) > 3600:
            await bot.send_message(uid, cur)
            cur = ""
        cur += "\n" + b
    if cur.strip():
        await bot.send_message(uid, cur)


@cb(r"^wrong_review:")
async def wrong_answer_review_cb(update, context):
    q = update.callback_query
    try:
        await send_review(context.bot, q.from_user.id, q.data.split(":", 1)[1])
        await q.answer("📩 Review bhej diya")
    except Forbidden:
        await q.answer("Pehle bot ko DM me /start karein, phir dobara dabayein.", show_alert=True)


# ───────────────────────────── scheduling ─────────────────────────────
async def run_scheduled(context):
    sid = context.job.data
    d = await schedules.get(sid)
    if not d:
        return
    await schedules.delete(sid)
    quiz = await get_quiz(d["quiz_id"])
    if not quiz:
        return
    if not await start_quiz(context, d["chat_id"], quiz, d["by"], private=d["chat_id"] > 0):
        await context.bot.send_message(d["chat_id"], "⚠️ Scheduled quiz skip hua: chat me quiz pehle se chal raha hai.")


def parse_hhmm(t):
    m = re.fullmatch(r"(\d{1,2}):(\d{2})", t.strip())
    if not m or int(m.group(1)) > 23 or int(m.group(2)) > 59:
        return None
    n = datetime.now(IST)
    dt = n.replace(hour=int(m.group(1)), minute=int(m.group(2)), second=0, microsecond=0)
    return dt if dt > n + timedelta(seconds=30) else dt + timedelta(days=1)


async def create_schedule(update, context, quiz, when):
    sid = secrets.token_hex(3)
    cid = update.effective_chat.id
    await schedules.put(sid, {"chat_id": cid, "quiz_id": quiz["_id"], "when": int(when.timestamp()), "by": update.effective_user.id})
    context.job_queue.run_once(run_scheduled, when, data=sid, name=f"sched:{sid}")
    await say(update, f"⏰ <b>{esc(quiz['title'])}</b> scheduled: {when:%d %b, %H:%M} IST\n🆔 <code>{sid}</code> (cancel: /rmschedule {sid})")


@cmd("schedule")
async def schedule_cmd(update, context):
    if not await need_admin(update, context):
        return
    quiz = await get_quiz(context.args[0]) if context.args else None
    if not quiz:
        return await say(update, "Usage: <code>/schedule quiz_id HH:MM</code> (IST)")
    if len(context.args) > 1:
        when = parse_hhmm(context.args[1])
        if not when:
            return await say(update, "❌ Time <code>HH:MM</code> (24h) me dein.")
        return await create_schedule(update, context, quiz, when)
    context.user_data["flow"] = {"name": "schedule", "qid": quiz["_id"]}
    await say(update, "⏰ Kis time (IST, <code>HH:MM</code> 24h) par quiz chalani hai?", reply_markup=fr(update))


@cmd("listschedule")
async def listschedule_cmd(update, context):
    rows = await schedules.find({"chat_id": update.effective_chat.id}, sort=("when", 1))
    if not rows:
        return await say(update, "Is chat me koi scheduled quiz nahi.")
    await say(update, "⏰ <b>Scheduled</b>\n" + "\n".join(
        f"• <code>{r['_id']}</code> — {datetime.fromtimestamp(r['when'], IST):%d %b %H:%M} — quiz <code>{r['quiz_id']}</code>" for r in rows))


@cmd("rmschedule")
async def rmschedule_cmd(update, context):
    if not await need_admin(update, context):
        return
    sid = context.args[0] if context.args else ""
    d = await schedules.get(sid)
    if not d or d["chat_id"] != update.effective_chat.id:
        return await say(update, "Usage: <code>/rmschedule id</code> (id /listschedule me hai)")
    await schedules.delete(sid)
    cancel_jobs(context, f"sched:{sid}")
    await say(update, "🗑 Schedule hata diya.")


async def cleanup_group_quiz_sessions(context, chat_id):
    await abort_session(context, chat_id, "cleanup")
    for r in await schedules.find({"chat_id": chat_id}):
        cancel_jobs(context, f"sched:{r['_id']}")
        await schedules.delete(r["_id"])


# ───────────────────────────── AI & study tools ─────────────────────────────
@cmd("setaikey")
async def setaikey_cmd(update, context):
    if update.effective_chat.type != ChatType.PRIVATE:
        return await say(update, "🔒 Key sirf private chat me bhejein.")
    if not context.args:
        return await say(update, "Usage: <code>/setaikey YOUR_GEMINI_KEY</code>\nFree key: aistudio.google.com/apikey")
    await gemini_keys.put(update.effective_user.id, {"key": context.args[0], "ts": now()})
    try:
        await update.effective_message.delete()
    except TelegramError:
        pass
    await context.bot.send_message(update.effective_chat.id, "✅ Aapki Gemini key save ho gayi (message delete kar diya).")


async def ai_guard(update, fn, *a, **kw):
    try:
        return await fn(*a, **kw)
    except Exception as e:
        log.warning("AI error: %r", e)
        await update.effective_message.reply_text("❌ " + esc(trunc(e, 400)))
        return None


async def media_parts(msg, max_mb=10):
    parts, text = [], ""
    if msg.photo:
        f = await msg.photo[-1].get_file()
        parts.append({"inline_data": {"mime_type": "image/jpeg", "data": base64.b64encode(bytes(await f.download_as_bytearray())).decode()}})
    elif msg.document:
        d = msg.document
        if (d.file_size or 0) > max_mb * 1024 * 1024:
            raise RuntimeError(f"File {max_mb} MB se badi hai.")
        b = bytes(await (await d.get_file()).download_as_bytearray())
        if (d.mime_type or "") == "application/pdf" or (d.file_name or "").lower().endswith(".pdf"):
            parts.append({"inline_data": {"mime_type": "application/pdf", "data": base64.b64encode(b).decode()}})
        else:
            text = b.decode("utf-8", "replace")[:200000]
    text += "\n" + (msg.text or msg.caption or "")
    if text.strip():
        parts.append({"text": text})
    return parts


SOLVE_PROMPT = ("Solve this question. If it is an MCQ, state the correct option first, then a brief step-by-step "
                "explanation. Reply in the same language as the question. Max 250 words.\n\nQuestion:\n")


@cmd("solve")
async def solve_cmd(update, context):
    m = update.effective_message
    args = " ".join(context.args)
    src = m.reply_to_message
    uid = update.effective_user.id

    if src.document and is_html_doc(src.document):
        try:
            title, hq = await qs_from_html_doc(src.document)
        except Exception:
            hq = []
        if hq:
            await update.effective_message.reply_document(io.BytesIO(quiz_to_txt(title, hq[:n]).encode()), filename="extracted.txt",
                                                          caption=f"✅ {len(hq[:n])} questions (direct HTML se). /create me ye file bhejkar quiz bana sakte hain.")
            return await wait.delete()

    async def go():
        parts = await media_parts(src) if src else []
        parts.append({"text": SOLVE_PROMPT + args})
        return await gemini(uid, parts=parts)
    if not args and not src:
        return await say(update, "Usage: <code>/solve question</code> ya kisi question/photo par reply karein.")
    wait = await say(update, "🧠 Solve ho raha hai…")
    out = await ai_guard(update, go)
    if out:
        await reply_long(m, out)
    await wait.delete()


@cb(r"^solve:inline:")
async def inline_solve_cb(update, context):
    q = update.callback_query
    ent = INLINE_SOLVE.get(q.data.split(":")[2])
    if not ent or time.time() - ent[1] > INLINE_TTL:
        return await q.answer("Request expire ho gayi, dobara search karein.", show_alert=True)
    await q.answer("Solving…")
    try:
        ans = await gemini(q.from_user.id, SOLVE_PROMPT + ent[0])
    except Exception as e:
        ans = "❌ " + str(e)
    await q.edit_message_text(f"❓ {esc(trunc(ent[0], 500))}\n\n{esc(trunc(ans, 3300))}")


async def simple_ai(update, context, template, usage, search=False, header=""):
    topic = " ".join(context.args).strip() or ((update.effective_message.reply_to_message.text or "") if update.effective_message.reply_to_message else "")
    if not topic:
        return await say(update, usage)
    wait = await say(update, "⏳ Ek minute…")

    async def go():
        text, src = await _gemini_raw(update.effective_user.id, template.format(t=topic), search=search)
        if search and src:
            text += "\n\nSources:\n" + "\n".join(f"• {trunc(t, 60)} {u}" for t, u in src)
        return text
    out = await ai_guard(update, go)
    if out:
        await reply_long(update.effective_message, (f"{header.format(t=trunc(topic.replace('*', ''), 80))}\n\n" if header else "") + out)
    await wait.delete()


@cmd("summary")
async def summary_cmd(update, context):
    await simple_ai(update, context, "Write a concise revision summary of: {t}\nUse short bullet points (max 20), key facts, dates, definitions. "
                    "Reply in the language of the topic.", "Usage: <code>/summary topic</code>", header="📚 **Summary — {t}**")


@cmd("search")
async def search_cmd(update, context):
    await simple_ai(update, context, "Answer using up-to-date web information, concisely, with key facts: {t}",
                    "Usage: <code>/search query</code>", search=True, header="🔎 **Search — {t}**")


@cmd("headlines")
async def headlines_cmd(update, context):
    key = f"headlines:{datetime.now(IST):%Y%m%d}"
    cached = await settings.get(key)
    if cached:
        return await reply_long(update.effective_message, cached["text"])
    wait = await say(update, "📰 Aaj ki khabrein…")

    async def go():
        t, src = await _gemini_raw(update.effective_user.id,
                                   f"Today is {datetime.now(IST):%d %B %Y}. Give the top 10 India news headlines of today for exam "
                                   "preparation, each in English and Hindi (one line each) with a 1-line context.", search=True)
        return t
    out = await ai_guard(update, go)
    if out:
        await settings.put(key, {"text": out})
        await reply_long(update.effective_message, "📰 " + out)
    await wait.delete()


@cmd("weakness")
async def weakness_cmd(update, context):
    uid = update.effective_user.id
    d = await mistakes.get(uid)
    if not d or len(d["items"]) < 5:
        return await say(update, "📭 Analysis ke liye kam se kam 5 galat answers chahiye. Pehle kuch quizzes khelein.")
    wait = await say(update, "🧠 Analysis ho raha hai…")
    sample = "\n".join(f"- {trunc(x['q'], 160)}" for x in d["items"][-60:])
    out = await ai_guard(update, gemini, uid, "These are questions a student answered wrongly:\n" + sample +
                         "\n\nAnalyse the learning gaps. Output a tree-structured report using ├─ and └─: Subject → Topic → specific weakness, "
                         "then 5 concrete study tips. Reply in the language most questions use.")
    if out:
        await reply_long(update.effective_message, out)
    await wait.delete()


@cmd("mistakes")
async def mistakes_cmd(update, context):
    d = await mistakes.get(update.effective_user.id)
    n = len(d["items"]) if d else 0
    if not n:
        return await say(update, "🎉 Abhi koi recorded mistake nahi hai.")
    await say(update, f"📝 <b>Mistakes</b>: {n} saved", reply_markup=Kb([
        [Btn("🔁 Revise 10", callback_data="mistakes_revise:10"), Btn("🔁 Revise 25", callback_data="mistakes_revise:25")],
        [Btn("📄 Export TXT", callback_data=f"mistakes_export:{min(n, 100)}"), Btn("🧠 Weakness", callback_data="mistakes_menu:weakness")]]))


@cb(r"^mistakes_menu:")
async def mistakes_menu_cb(update, context):
    await update.callback_query.answer()
    await weakness_cmd(update, context)


@cb(r"^mistakes_revise:")
async def mistakes_revise_start(update, context):
    q = update.callback_query
    uid = q.from_user.id
    d = await mistakes.get(uid)
    await q.answer()
    if not d:
        return
    items = random.sample(d["items"], min(int(q.data.split(":")[1]), len(d["items"])))
    quiz = {"_id": "mistakes", "title": "Mistakes Revision", "owner": uid, "timer": 30, "negative": 0, "questions": items}
    if not await start_quiz(context, uid, quiz, uid, private=True):
        await context.bot.send_message(uid, "⚠️ Pehle chal rahe quiz ko /stop karein.")


@cb(r"^mistakes_export:")
async def mistakes_export_start(update, context):
    q = update.callback_query
    uid = q.from_user.id
    last = await limits.get(f"{uid}:mexp")
    if last and now() - last["ts"] < 15 * 86400 and uid != OWNER_ID:
        return await q.answer("Export 15 din me ek baar hi ho sakta hai.", show_alert=True)
    d = await mistakes.get(uid)
    await q.answer()
    if d:
        await limits.put(f"{uid}:mexp", {"ts": now()})
        n = int(q.data.split(":")[1])
        await context.bot.send_document(uid, io.BytesIO(quiz_to_txt("My Mistakes", d["items"][-n:]).encode()), filename="mistakes.txt")


@cmd("extq")
async def extq_cmd(update, context):
    src = update.effective_message.reply_to_message
    if not src or not (src.photo or src.document):
        return await say(update, "Usage: photo / PDF / HTML file par reply karke <code>/extq [N]</code>")
    n = int(context.args[0]) if context.args and context.args[0].isdigit() else 100
    uid = update.effective_user.id
    wait = await say(update, "🔎 Questions extract ho rahe hain…")

    async def go():
        parts = await media_parts(src)
        parts.append({"text": f"Extract up to {n} multiple-choice questions from the provided content (OCR if needed). Keep the original language. "
                              'Return ONLY a JSON array: [{"q":"..","options":[".."],"answer":0,"exp":""}] with answer = 0-based index of the correct '
                              "option (solve it yourself if the key is missing)."})
        qs = [x for x in (norm_q(i) for i in parse_json(await gemini(uid, parts=parts, json_mode=True))) if x]
        if not qs:
            raise RuntimeError("Koi question nahi mila.")
        return qs
    qs = await ai_guard(update, go)
    if qs:
        await update.effective_message.reply_document(io.BytesIO(quiz_to_txt("Extracted", qs).encode()), filename="extracted.txt",
                                                      caption=f"✅ {len(qs)} questions. /create me ye file bhejkar quiz bana sakte hain.")
    await wait.delete()


@cmd("poll")
async def poll_cmd(update, context):
    src = update.effective_message.reply_to_message
    q = poll_to_q(src.poll) if src and src.poll else None
    if not q:
        return await say(update, "Kisi <b>forwarded quiz poll</b> par reply karke /poll bhejein (private chat me).")
    await update.effective_message.reply_document(io.BytesIO(quiz_to_txt("Poll", [q]).encode()), filename="poll.txt")


@cmd("modelpaper")
async def modelpaper_cmd(update, context):
    exam = " ".join(context.args).strip()
    if not exam:
        return await say(update, "Usage: <code>/modelpaper exam name</code>")
    tok = secrets.token_hex(4)
    MP_PENDING[tok] = (exam, update.effective_user.id)
    langs = ["Hindi", "English", "Hindi + English"]
    await say(update, f"🌐 <b>{esc(exam)}</b> — paper ki bhasha?", reply_markup=Kb([[Btn(l, callback_data=f"mp_lang:{tok}:{i}") for i, l in enumerate(langs)]]))


@cb(r"^mp_lang:")
async def modelpaper_language_cb(update, context):
    q = update.callback_query
    _, tok, idx = q.data.split(":")
    ent = MP_PENDING.get(tok)
    if not ent or ent[1] != q.from_user.id:
        return await q.answer("Ye request aapki nahi / expire ho gayi.", show_alert=True)
    MP_PENDING.pop(tok)
    uid, lang = q.from_user.id, ["Hindi", "English", "Hindi and English (bilingual)"][int(idx)]
    if not await use_limit(uid, "modelpaper", 1, 1):
        return await q.answer("Aaj ki /modelpaper limit (1/day) khatam.", show_alert=True)
    await q.answer()
    await q.edit_message_text(f"⏳ <b>{esc(ent[0])}</b> ka model paper ban raha hai (1-2 minute)…")
    try:
        pattern, _ = await _gemini_raw(uid, f"Research the latest exam pattern (subjects, number of questions, marks, negative marking) of: {ent[0]}. Summarise in 8 lines.", search=True)
        qs = []
        for part in range(2):
            qs += await gen_questions(uid, f"{ent[0]} model paper ({lang}); follow this pattern, cover all subjects proportionally:\n{pattern}", 25, "exam-level", mix=True)
        txt = f"# {ent[0]} — Model Paper\n\nPattern:\n{pattern}\n\n" + quiz_to_txt(ent[0] + " Model Paper", qs)
        await context.bot.send_document(q.message.chat.id, io.BytesIO(txt.encode()), filename="model_paper.txt",
                                        caption="✅ Model paper ready. /create me bhejkar quiz bhi bana sakte hain.")
        await q.message.delete()
    except Exception as e:
        await refund_limit(uid, "modelpaper")
        await q.edit_message_text("❌ " + esc(trunc(e, 300)))


# ----- /aiquiz and /aitxt (conversational) -----
@cmd("aiquiz")
async def aiquiz_cmd(update, context):
    topic = " ".join(context.args).strip() if context.args else ""
    flow = {"name": "aiquiz", "step": "count" if topic else "topic", "topic": topic}
    context.user_data["flow"] = flow
    uid = update.effective_user.id
    await context.bot.send_message(update.effective_chat.id, ("🤖 Kitne questions (1–50)?" if topic else "🤖 <b>AI Quiz</b>\nTopic bhejein:"),
                                   reply_markup=ForceReply(selective=True) if update.effective_chat.type != ChatType.PRIVATE else None)


@cmd("aitxt")
async def aitxt_cmd(update, context):
    topic = " ".join(context.args).strip() if context.args else ""
    context.user_data["flow"] = {"name": "aitxt", "step": "count" if topic else "topic", "topic": topic}
    await context.bot.send_message(update.effective_chat.id, ("📄 Kitne questions (1–150)?" if topic else "📄 <b>AI TXT</b>\nTopic bhejein:"),
                                   reply_markup=ForceReply(selective=True) if update.effective_chat.type != ChatType.PRIVATE else None)


@cmd("endaiquiz")
async def endaiquiz_cmd(update, context):
    flow = context.user_data.get("flow")
    if flow and flow["name"] in ("aiquiz", "aitxt"):
        context.user_data.pop("flow")
        return await say(update, "✅ AI generation setup cancel.")
    await say(update, "Koi AI setup chal nahi raha.")


async def ai_flow(update, context, flow):
    m = update.effective_message
    t = (m.text or "").strip()
    if not t:
        return
    is_txt = flow["name"] == "aitxt"
    cap = 150 if is_txt else 50
    if flow["step"] == "topic":
        flow["topic"], flow["step"] = trunc(t, 200), "count"
        return await m.reply_text(f"Kitne questions (1–{cap})?", reply_markup=fr(update))
    if flow["step"] == "count":
        if not t.isdigit() or not 1 <= int(t) <= cap:
            return await m.reply_text(f"1 se {cap} ke beech number bhejein.")
        flow["count"] = int(t)
        if is_txt:
            flow["step"] = "extra"
            return await m.reply_text("Extra instruction (max 100 chars) ya <code>skip</code>:", reply_markup=fr(update))
        flow["step"] = "diff"
        return await m.reply_text("🎚 Difficulty chunein:", reply_markup=Kb([[Btn("Easy", callback_data="aid:easy"), Btn("Medium", callback_data="aid:medium"),
                                                                              Btn("Hard", callback_data="aid:hard")]]))
    if flow["step"] == "extra":
        context.user_data.pop("flow")
        uid = update.effective_user.id
        extra = "" if t.lower() == "skip" else t[:100]
        if not await use_limit(uid, "aitxt", 2, 15):
            return await m.reply_text("⛔ Aaj ki AI limit khatam (free 2/day, premium 15/day).")
        wait = await m.reply_text(f"⏳ <b>{esc(flow['topic'])}</b> ke {flow['count']} questions ban rahe hain…")
        try:
            qs = await gen_questions(uid, flow["topic"], flow["count"], "mixed", extra, mix=True)
            await m.reply_document(io.BytesIO(quiz_to_txt(flow["topic"], qs).encode()), filename="ai_quiz.txt",
                                   caption=f"✅ {len(qs)} questions • /create me bhejkar quiz banayein")
        except Exception as e:
            await refund_limit(uid, "aitxt")
            await m.reply_text("❌ " + esc(trunc(e, 300)))
        await wait.delete()


@cb(r"^aid:")
async def ai_diff_cb(update, context):
    q = update.callback_query
    flow = context.user_data.get("flow")
    if not flow or flow["name"] != "aiquiz" or flow.get("step") != "diff":
        return await q.answer("Ye aapka active /aiquiz nahi hai.", show_alert=True)
    context.user_data.pop("flow")
    uid, diff = q.from_user.id, q.data.split(":")[1]
    await q.answer()
    if not await use_limit(uid, "aiquiz", 2, 15):
        return await q.edit_message_text("⛔ Aaj ki AI limit khatam (free 2/day, premium 15/day).")
    await q.edit_message_text(f"⏳ <b>{esc(flow['topic'])}</b> ke {flow['count']} questions ban rahe hain…")
    try:
        qs = await gen_questions(uid, flow["topic"], flow["count"], diff)
        quiz = await save_quiz(uid, "AI: " + trunc(flow["topic"], 90), qs, 30)
        await q.edit_message_text("✅ <b>AI quiz ready!</b>\n\n" + quiz_card(quiz), reply_markup=card_kb(quiz["_id"], context.bot.username))
    except Exception as e:
        await refund_limit(uid, "aiquiz")
        await q.edit_message_text("❌ " + esc(trunc(e, 300)))


async def schedule_flow(update, context, flow):
    m = update.effective_message
    when = parse_hhmm(m.text or "")
    if not when:
        return await m.reply_text("❌ <code>HH:MM</code> (24h, IST) me bhejein, jaise <code>19:30</code>.")
    context.user_data.pop("flow")
    quiz = await get_quiz(flow["qid"])
    if quiz:
        await create_schedule(update, context, quiz, when)


async def html_autocreate(update, context):
    m, uid = update.effective_message, update.effective_user.id
    if (m.document.file_size or 0) > 15 * 1024 * 1024:
        return await m.reply_text("❌ File 15 MB se badi hai.")
    wait = await m.reply_text("📥 HTML file padh raha hoon…")
    try:
        title, qs = await qs_from_html_doc(m.document)
    except Exception:
        log.exception("html import failed")
        title, qs = "", []
    if not qs:
        return await wait.edit_text("❌ Is HTML me koi quiz questions nahi mile.\nQuestions ek JS array (question/options/correct) me hone chahiye.")
    quiz = await save_quiz(uid, title, qs[:500], 30)
    await wait.edit_text(f"✅ <b>{len(qs[:500])} questions import hue — Quiz ban gayi!</b>\n\n" + quiz_card(quiz),
                         reply_markup=card_kb(quiz["_id"], context.bot.username))


async def flow_router(update, context):
    flow = context.user_data.get("flow")
    m = update.effective_message
    if (m and m.text and update.effective_chat.type == ChatType.PRIVATE and (not flow or flow["name"] == "create")
            and URL_ONLY.match(m.text.strip())):
        return await url_import(update, context, m.text.strip())
    if not flow:
        if m and m.document and is_html_doc(m.document) and update.effective_chat.type == ChatType.PRIVATE:
            return await html_autocreate(update, context)
        return
    n = flow["name"]
    if n in ("create", "edit_addq"):
        if update.effective_chat.type == ChatType.PRIVATE:
            await collect_step(update, context, flow)
    elif n == "edit":
        await edit_value(update, context, flow)
    elif n in ("aiquiz", "aitxt"):
        await ai_flow(update, context, flow)
    elif n == "schedule":
        await schedule_flow(update, context, flow)


# ───────────────────────────── rich text helpers ─────────────────────────────
def md_to_tg(text):
    """Gemini-style Markdown -> Telegram HTML (bold, italic, code, pre, bullets, links)."""
    blocks = []
    text = fix_math(text)

    def keep(m):
        blocks.append(esc(m.group(1).strip("\n")))
        return f"\x00{len(blocks) - 1}\x00"
    t = re.sub(r"```[\w+-]*\n?(.*?)```", keep, text, flags=re.S)
    t = re.sub(r"^\s*(?:-{3,}|\*{3,}|_{3,})\s*$", "❀ ━━━━ ✦ ━━━━ ❀", t, flags=re.M)
    t = esc(t)
    t = re.sub(r"`([^`\n]+)`", r"<code>\1</code>", t)
    t = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", t)
    t = re.sub(r"(?<![\w*])\*(?![\s*])(.+?)(?<![\s*])\*(?![\w*])", r"<i>\1</i>", t)
    t = re.sub(r"^\s*#{1,6}\s*(.+)$", r"\n<b>\1</b>", t, flags=re.M)
    t = re.sub(r"^\s*[-*]\s+", "• ", t, flags=re.M)
    t = re.sub(r"\[([^\]]+)\]\((https?://[^)\s]+)\)", r'<a href="\2">\1</a>', t)
    return re.sub(r"\x00(\d+)\x00", lambda m: f"<pre>{blocks[int(m.group(1))]}</pre>", t)


def md_inline(s):
    s = esc(s)
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
    s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
    s = re.sub(r"(?<![\w*])\*(?![\s*])(.+?)(?<![\s*])\*(?![\w*])", r"<em>\1</em>", s)
    return re.sub(r"\[([^\]]+)\]\((https?://[^)\s]+)\)", r'<a href="\2" target="_blank" rel="noopener">\1</a>', s)


def md_to_html(md, toc=None):
    """Small, safe Markdown -> HTML (everything is escaped first)."""
    out, lst, lines, i = [], None, md.replace("\r", "").split("\n"), 0

    def close():
        nonlocal lst
        if lst:
            out.append(f"</{lst}>")
            lst = None

    def cells(ln):
        return [c.strip() for c in ln.strip().strip("|").split("|")]
    sep = re.compile(r"\s*\|?\s*:?-{2,}:?\s*(\|\s*:?-{2,}:?\s*)*\|?\s*")
    while i < len(lines):
        ln = lines[i].rstrip()
        if ln.strip().startswith("```"):
            close()
            j, buf = i + 1, []
            while j < len(lines) and not lines[j].strip().startswith("```"):
                buf.append(lines[j])
                j += 1
            out.append("<pre>" + esc("\n".join(buf)) + "</pre>")
            i = j + 1
            continue
        if ln.strip().startswith("|") and i + 1 < len(lines) and sep.fullmatch(lines[i + 1]):
            close()
            head, j, rows = cells(ln), i + 2, []
            while j < len(lines) and lines[j].strip().startswith("|"):
                rows.append(cells(lines[j]))
                j += 1
            out.append("<div class=tw><table><thead><tr>" + "".join(f"<th>{md_inline(c)}</th>" for c in head) + "</tr></thead><tbody>" +
                       "".join("<tr>" + "".join(f"<td>{md_inline(c)}</td>" for c in r) + "</tr>" for r in rows) + "</tbody></table></div>")
            i = j
            continue
        m = re.match(r"^(#{1,4})\s+(.*)", ln)
        if m:
            close()
            lv, htxt, attrs = len(m.group(1)), m.group(2), ""
            if re.search(r"tl;?dr", htxt, re.I):
                attrs = ' class="tldr"'
            elif re.search(r"key takeaways|मुख्य बातें|निष्कर्ष", htxt, re.I):
                attrs = ' class="key"'
            if lv == 2 and toc is not None:
                hid = f"s{len(toc)}"
                toc.append((hid, re.sub(r"[*_`]", "", htxt)))
                attrs += f' id="{hid}"'
            out.append(f"<h{lv}{attrs}>{md_inline(htxt)}</h{lv}>")
        elif re.match(r"^\s*[-*•]\s+", ln):
            if lst != "ul":
                close()
                out.append("<ul>")
                lst = "ul"
            out.append("<li>" + md_inline(re.sub(r"^\s*[-*•]\s+", "", ln)) + "</li>")
        elif re.match(r"^\s*\d+[\.\)]\s+", ln):
            if lst != "ol":
                close()
                out.append("<ol>")
                lst = "ol"
            out.append("<li>" + md_inline(re.sub(r"^\s*\d+[\.\)]\s+", "", ln)) + "</li>")
        elif ln.startswith(">"):
            close()
            out.append("<blockquote>" + md_inline(ln.lstrip("> ")) + "</blockquote>")
        elif re.fullmatch(r"-{3,}|\*{3,}", ln.strip()):
            close()
            out.append("<hr>")
        elif not ln.strip():
            close()
        else:
            close()
            out.append("<p>" + md_inline(ln) + "</p>")
        i += 1
    close()
    return "\n".join(out)


NOTES_TMPL = r"""<!doctype html><html lang="hi"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>__TITLE__</title><link href="https://fonts.googleapis.com/css2?family=Noto+Sans+Devanagari:wght@400;600;700&family=Inter:wght@400;600;700&display=swap" rel="stylesheet">
<style>:root{--bg:#f3f5fb;--card:#fff;--ink:#0f172a;--mut:#64748b;--ac:#2563eb;--ac2:#7c3aed;--line:#e2e8f0;--soft:#eef2ff;--fs:17px}
:root[data-theme=dark]{--bg:#0b1020;--card:#131a2e;--ink:#e5e7eb;--mut:#94a3b8;--ac:#7aa7ff;--ac2:#a78bfa;--line:#26304d;--soft:#1b2440}
@media(prefers-color-scheme:dark){:root:not([data-theme=light]){--bg:#0b1020;--card:#131a2e;--ink:#e5e7eb;--mut:#94a3b8;--ac:#7aa7ff;--ac2:#a78bfa;--line:#26304d;--soft:#1b2440}}
*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;background:var(--bg);color:var(--ink);font:var(--fs)/1.8 'Noto Sans Devanagari','Inter',system-ui,sans-serif}
#bar{position:fixed;top:0;left:0;height:4px;width:0;background:linear-gradient(90deg,var(--ac),var(--ac2));z-index:20}
header{background:linear-gradient(135deg,#2563eb,#7c3aed);color:#fff;padding:44px 20px 70px;text-align:center}
header h1{margin:0 auto 12px;max-width:860px;font-size:1.9rem;line-height:1.35}
.meta{display:inline-block;background:#ffffff26;border-radius:999px;padding:4px 16px;font-size:.85rem;margin:0 4px 8px}
header a.yt{display:inline-block;margin-top:6px;background:#fff;color:#4338ca;text-decoration:none;font-weight:700;padding:8px 20px;border-radius:999px;font-size:.9rem}
.tools{position:sticky;top:8px;z-index:10;max-width:860px;margin:-30px auto 14px;display:flex;gap:8px;justify-content:flex-end;padding:0 12px}
.tools button{border:0;background:var(--card);color:var(--ink);box-shadow:0 2px 10px #0003;border-radius:12px;padding:8px 14px;font-size:.95rem;cursor:pointer}
main,nav.toc{max-width:860px;margin:0 auto 18px;background:var(--card);border-radius:20px;padding:26px 30px;box-shadow:0 6px 26px #0002}
nav.toc ol{margin:.6em 0 0;padding-left:1.3em;columns:2;column-gap:28px}nav.toc a{color:var(--ink);text-decoration:none}nav.toc a:hover{color:var(--ac)}
nav.toc b{color:var(--ac);font-size:1.05em}
h2{color:var(--ac);margin:1.8em 0 .5em;padding:.15em 0 .25em .7em;border-left:5px solid var(--ac);line-height:1.35}h3{margin:1.4em 0 .3em}
h2.tldr{margin-top:0}h2.tldr+p,h2.tldr+ul{background:linear-gradient(135deg,#2563eb14,#7c3aed14);border:1px solid var(--line);border-radius:14px;padding:14px 18px}
h2.key{color:#16a34a;border-color:#16a34a}h2.key+ul{background:#16a34a14;border:1px solid #16a34a55;border-radius:14px;padding:14px 18px 14px 36px}
li{margin:.35em 0}p{margin:.7em 0}strong{color:var(--ac)}blockquote{margin:1em 0;padding:.6em 1.1em;border-left:4px solid var(--ac2);background:var(--soft);border-radius:0 12px 12px 0}
code,pre{background:#64748b22;border-radius:6px;padding:.1em .4em;font-size:.9em}pre{padding:12px;overflow:auto}
.tw{overflow-x:auto}table{border-collapse:collapse;width:100%;margin:1em 0;font-size:.95em}th,td{border:1px solid var(--line);padding:8px 12px;text-align:left}th{background:var(--soft);color:var(--ac)}
a.ts{background:var(--soft);color:var(--ac);text-decoration:none;border-radius:8px;padding:1px 9px;font-size:.82em;font-weight:700;white-space:nowrap}
footer{text-align:center;color:var(--mut);font-size:.85rem;padding:6px 0 36px}
@media(max-width:640px){main,nav.toc{border-radius:0;padding:20px 18px}nav.toc ol{columns:1}header h1{font-size:1.5rem}}
@media print{body{background:#fff;color:#000;font-size:12pt}#bar,.tools,header a.yt{display:none}header{padding:18px;background:#2563eb!important;-webkit-print-color-adjust:exact;print-color-adjust:exact}main,nav.toc{box-shadow:none;margin:0 0 10px;padding:8px}h2{break-after:avoid}}
</style></head><body><div id="bar"></div>
<header><h1>__TITLE__</h1><div>__META__</div><a class="yt" href="__URL__" target="_blank" rel="noopener">▶ Video dekhein</a></header>
<div class="tools"><button onclick="fz(-1)">A−</button><button onclick="fz(1)">A+</button><button onclick="th()">🌓</button><button onclick="window.print()">🖨 PDF</button></div>
__TOC__<main>__BODY__</main><footer>__BRAND__</footer>
<script>const r=document.documentElement;let fs=17;
function th(){const d=r.dataset.theme==='dark'||(!r.dataset.theme&&matchMedia('(prefers-color-scheme:dark)').matches);r.dataset.theme=d?'light':'dark'}
function fz(d){fs=Math.max(13,Math.min(26,fs+d));r.style.setProperty('--fs',fs+'px')}
addEventListener('scroll',()=>{const h=r;document.getElementById('bar').style.width=(h.scrollTop/((h.scrollHeight-h.clientHeight)||1)*100)+'%'});</script>
</body></html>"""


def notes_html(title, md, url):
    toc = []
    body = re.sub(r"^<h1>.*?</h1>\s*", "", md_to_html(md, toc), count=1, flags=re.S)

    def ts(m):
        a, b, c = m.group(1), m.group(2), m.group(3)
        secs = int(a) * 3600 + int(b) * 60 + int(c) if c else int(a) * 60 + int(b)
        label = f"{a}:{b}:{c}" if c else f"{a}:{b}"
        return f'<a class="ts" href="{esc(url)}?t={secs}s" target="_blank" rel="noopener">▶ {label}</a>'
    body = re.sub(r"[\(\[](\d{1,2}):(\d{2})(?::(\d{2}))?[\)\]]", ts, body)
    words = len(re.sub(r"<[^>]+>", " ", body).split())
    meta = (f'<span class="meta">⏱ {max(1, round(words / 180))} min read</span><span class="meta">📝 {words} words</span>'
            f'<span class="meta">🎬 YouTube notes</span>')
    toc_html = ("<nav class=toc><b>📑 Contents</b><ol>" + "".join(f'<li><a href="#{i}">{esc(t)}</a></li>' for i, t in toc) + "</ol></nav>") if len(toc) > 2 else ""
    return (NOTES_TMPL.replace("__TITLE__", esc(title)).replace("__URL__", esc(url)).replace("__BRAND__", esc(PDF_BRAND))
            .replace("__META__", meta).replace("__TOC__", toc_html).replace("__BODY__", body))


# ───────────────────────────── /yt2notes ─────────────────────────────
YT_RE = re.compile(r"(?:youtube\.com/(?:watch\?(?:[^\s&]*&)*v=|shorts/|live/|embed/)|youtu\.be/)([\w-]{11})")
YT_PENDING = {}
YT_STYLES = {"detailed": ("📖 Detailed", "detailed study notes with clear sections"),
             "concise": ("⚡ Concise", "concise revision notes in tight bullet points"),
             "exam": ("🎯 Exam focus", "exam-focused notes: key facts, one-liners, likely MCQ points, and 10 practice MCQs with answers at the end")}
YT_SIZES = {"short": ("Short", "about 600 words"), "medium": ("Medium", "about 1500 words"), "long": ("Long", "about 3000 words")}


def yt_cancel_row(tok):
    return [Btn("✖️ Cancel", callback_data=f"yt2notes_cancel:{tok}")]


# ───────────────────────────── notes markdown -> PDF (used by /yt2notes) ─────────────────────────────
def build_notes_pdf(title, md, url, fonts, brand):
    from fpdf import FPDF
    navy, ink, blue = (30, 58, 138), (17, 24, 39), (37, 99, 235)
    reg, bold = fonts.get("reg"), fonts.get("bold") or fonts.get("reg")
    if not reg:
        raise RuntimeError("PDF font nahi mila. Repo me fonts/NotoSansDevanagari-Regular.ttf aur -Bold.ttf daal dein.")

    class NP(FPDF):
        def header(s):
            s.set_font("QX", "B", 9)
            s.set_text_color(110, 110, 110)
            s.set_xy(15, 7)
            s.cell(130, 5, trunc(title, 70))
            s.cell(50, 5, brand, align="R")
            s.set_draw_color(*navy)
            s.set_line_width(0.5)
            s.line(15, 13, 195, 13)

        def footer(s):
            s.set_y(-11)
            s.set_font("QX", "", 8.5)
            s.set_text_color(120, 120, 120)
            s.cell(0, 5, f"Page {s.page_no()}/{{nb}}", align="C")

    pdf = NP(format="A4")
    pdf.alias_nb_pages()
    pdf.set_margins(15, 18, 15)
    pdf.set_auto_page_break(True, 16)
    for st, f in (("", reg), ("B", bold), ("I", reg), ("BI", bold)):
        pdf.add_font("QX", st, f)
    try:
        pdf.set_text_shaping(True)
    except Exception:
        log.warning("text shaping unavailable")
    pdf.add_page()

    def txt(s):
        s = latex_to_text(s)
        s = s.replace("--", "–").replace("__", "_")
        return re.sub(r"(?<!\*)\*(?!\*)", "", s).replace("`", "")

    def para(text, size=10.5, indent=0, lh=5.8, color=ink, style=""):
        pdf.set_font("QX", style, size)
        pdf.set_text_color(*color)
        pdf.set_x(15 + indent)
        pdf.multi_cell(180 - indent, lh, txt(text), markdown=True, new_x="LMARGIN", new_y="NEXT")

    rows = []

    def flush_table():
        nonlocal rows
        if not rows:
            return
        data = [r for r in rows if not re.fullmatch(r"[\s|:\-]+", "|".join(r))]
        rows = []
        if not data:
            return
        pdf.ln(1)
        try:
            with pdf.table(text_align="LEFT", line_height=5.5, first_row_as_headings=True) as t:
                for i, r in enumerate(data):
                    row = t.row()
                    for c_ in r:
                        row.cell(txt(c_.strip()))
        except Exception:
            for r in data:
                para("  |  ".join(r), 9.5)
        pdf.ln(2)

    pdf.set_font("QX", "B", 20)
    pdf.set_text_color(*navy)
    pdf.multi_cell(0, 9.5, txt(title), new_x="LMARGIN", new_y="NEXT")
    if url:
        pdf.set_font("QX", "", 9.5)
        pdf.set_text_color(*blue)
        pdf.cell(0, 6, url, link=url, new_x="LMARGIN", new_y="NEXT")
    pdf.ln(2)
    first_h1 = True
    for raw in md.splitlines():
        line = raw.rstrip()
        if line.lstrip().startswith("|"):
            rows.append([c for c in line.strip().strip("|").split("|")])
            continue
        flush_table()
        if not line.strip():
            pdf.ln(1.5)
            continue
        m = re.match(r"^(#{1,4})\s*(.*)$", line)
        if m:
            lvl, t = len(m.group(1)), m.group(2)
            if lvl == 1 and first_h1:
                first_h1 = False
                continue  # title already printed
            pdf.ln(2.5 if lvl > 1 else 4)
            if lvl <= 2:
                para(t, 14.5, lh=7.5, color=navy, style="B")
                pdf.set_draw_color(*navy)
                pdf.set_line_width(0.3)
                pdf.line(15, pdf.get_y(), 195, pdf.get_y())
                pdf.ln(1.5)
            else:
                para(t, 12, lh=6.5, color=blue, style="B")
            continue
        b = re.match(r"^(\s*)([-*•]|\d+[.)])\s+(.*)$", line)
        if b:
            ind = 4 + min(len(b.group(1)) // 2, 3) * 5
            mark = "•" if b.group(2) in "-*•" else b.group(2)
            para(f"{mark}  {b.group(3)}", indent=ind)
            continue
        if line.startswith(">"):
            para(line.lstrip("> "), 10, indent=4, color=(70, 70, 70), style="I")
            continue
        para(line)
    flush_table()
    return bytes(pdf.output())


@cmd("yt2notes")
async def yt2notes_cmd(update, context):
    m = update.effective_message
    src = m.reply_to_message
    blob = " ".join(context.args or []) + " " + ((src.text or src.caption or "") if src else "")
    mt = YT_RE.search(blob)
    if not mt:
        return await say(update, "🎬 <b>YouTube → Notes</b>\n<blockquote>/yt2notes &lt;youtube link&gt; [hindi|english]</blockquote>\n"
                                 "Link ke saath ya kisi link wale message par reply karke bhejein.")
    for k in [k for k, v in YT_PENDING.items() if time.time() - v["ts"] > 1800]:
        YT_PENDING.pop(k, None)
    tok = secrets.token_hex(4)
    lang = "english" if re.search(r"\benglish\b", blob, re.I) else "hindi"
    YT_PENDING[tok] = {"uid": update.effective_user.id, "vid": mt.group(1), "lang": lang, "ts": time.time()}
    rows = [[Btn(l, callback_data=f"yt2notes_style:{tok}:{k}")] for k, (l, _) in YT_STYLES.items()] + [yt_cancel_row(tok)]
    await say(update, f"🎬 <b>YouTube → Notes</b>\n<blockquote>🔗 youtu.be/{mt.group(1)}\n🌐 Language: {lang.title()}</blockquote>\nNotes ka <b>style</b> chunein:",
              reply_markup=Kb(rows))


async def yt_entry(q, tok):
    ent = YT_PENDING.get(tok)
    if not ent:
        await q.answer("Request expire ho gayi, /yt2notes dobara chalayein.", show_alert=True)
    elif ent["uid"] != q.from_user.id:
        await q.answer("Ye request aapki nahi hai.", show_alert=True)
    else:
        return ent
    return None


@cb(r"^yt2notes_cancel:")
async def yt2notes_cancel_callback(update, context):
    q = update.callback_query
    tok = q.data.split(":")[1]
    if await yt_entry(q, tok):
        YT_PENDING.pop(tok, None)
        await q.answer()
        await q.edit_message_text("✖️ Cancel ho gaya.")


@cb(r"^yt2notes_style:")
async def yt2notes_style_callback(update, context):
    q = update.callback_query
    _, tok, style = q.data.split(":")
    ent = await yt_entry(q, tok)
    if not ent:
        return
    ent["style"] = style
    await q.answer()
    await q.edit_message_text("📏 Notes ka <b>size</b> chunein:", reply_markup=Kb(
        [[Btn(l, callback_data=f"yt2notes_size:{tok}:{k}") for k, (l, _) in YT_SIZES.items()], yt_cancel_row(tok)]))


@cb(r"^yt2notes_size:")
async def yt2notes_size_callback(update, context):
    q = update.callback_query
    _, tok, size = q.data.split(":")
    ent = await yt_entry(q, tok)
    if not ent:
        return
    YT_PENDING.pop(tok, None)
    uid, vid = ent["uid"], ent["vid"]
    if not await use_limit(uid, "yt2notes", 2, 15):
        return await q.answer("Aaj ki /yt2notes limit khatam (free 2/day, premium 15/day).", show_alert=True)
    await q.answer()
    await q.edit_message_text("⏳ Video dekh kar notes ban rahe hain…\n<i>(lamba video ho to 2–4 minute lag sakte hain)</i>")
    url = f"https://www.youtube.com/watch?v={vid}"
    lang_name = "Hindi (Devanagari)" if ent["lang"] == "hindi" else "English"
    prompt = (f"Watch this YouTube video carefully and write {YT_STYLES[ent['style']][1]} in {lang_name}. Target length: {YT_SIZES[size][1]}. "
              "Use Markdown: start with '# <video title>', then '## TL;DR' (3 short lines), then sections with '##' headings, bullet points, "
              "**bold** key terms and tables where useful; put (mm:ss) timestamps next to major sections when possible; end with '## Key takeaways'. "
              "Use only what is in the video; do not invent facts.")
    try:
        md, _ = await _gemini_raw(uid, parts=[{"file_data": {"file_uri": url}}, {"text": prompt}], timeout=420, max_tokens=32000)
        mt = re.search(r"^#\s+(.+)$", md, re.M)
        title = re.sub(r"[*_`]", "", mt.group(1)).strip() if mt else "YouTube Notes"
        tl = re.search(r"^##\s*TL;?DR[^\n]*\n(.*?)(?=\n##|\Z)", md, re.S | re.M | re.I)
        tldr = re.sub(r"[*_`#>]", "", tl.group(1)).strip() if tl else ""
        cap = f"📝 <b>{esc(trunc(title, 150))}</b>\n" + (f"<blockquote>{esc(trunc(tldr, 600))}</blockquote>\n" if tldr else "") + "🌐 Browser me kholein • Print → Save as PDF"
        try:
            fonts = await pdf_fonts()
            pdf_data = await asyncio.to_thread(build_notes_pdf, title, md, f"https://youtu.be/{vid}", fonts, PDF_BRAND)
            await context.bot.send_document(q.message.chat.id, io.BytesIO(pdf_data), filename=f"notes_{vid}.pdf",
                                            caption=cap.replace("🌐 Browser me kholein • Print → Save as PDF", "📄 PDF notes"))
        except Exception as pe:
            log.warning("notes pdf failed, sending html: %r", pe)
            await context.bot.send_document(q.message.chat.id, io.BytesIO(notes_html(title, md, f"https://youtu.be/{vid}").encode("utf-8")),
                                            filename=f"notes_{vid}.html", caption=cap)
        await q.message.delete()
    except Exception as e:
        await refund_limit(uid, "yt2notes")
        log.warning("yt2notes failed: %r", e)
        await q.edit_message_text("❌ " + esc(trunc(e, 350)) + "\n<i>Video public hona chahiye (private/age-restricted nahi).</i>")


# ───────────────────────────── /pdf ─────────────────────────────
PDF_BRAND = os.getenv("PDF_BRAND", "निकुंज श्रीपदम")
PDF_MODES = {"ans": "📕 With answers", "paper": "📝 Paper only", "key": "🔑 Paper + answer key"}
PDF_THEMES = {"kumkum": (110, 15, 30), "navy": (30, 58, 138), "blue": (37, 99, 235), "green": (22, 163, 74), "orange": (234, 88, 12),
              "purple": (124, 58, 237), "red": (220, 38, 38), "dark": (30, 41, 59)}
PDF_THEME = os.getenv("PDF_THEME", "kumkum")
PDF_LINK = os.getenv("PDF_LINK", "")
FONT_DIR = os.path.join(DATA_DIR, "fonts")
_GH = "https://github.com/{r}/raw/main/{p}/{n}-{w}.ttf"
DEJAVU = ("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf")
EMOJI_RE = re.compile("[\U0001F000-\U0010FFFF\u2600-\u27BF\u2B00-\u2BFF\uFE00-\uFE0F]")
PDF_FORMAT = {"ans": "Style 2", "paper": "Style 2", "key": "Style 2"}
PDF_BANNER = {"ans": "QUESTIONS & DETAILED SOLUTIONS", "paper": "QUESTION PAPER", "key": "QUESTION PAPER"}


def tint(c, k):
    return tuple(int(255 - (255 - x) * k) for x in c)


def _font_ok(path):
    try:
        with open(path, "rb") as f:
            head = f.read(4)
        return os.path.getsize(path) > 40000 and head in (b"\x00\x01\x00\x00", b"OTTO", b"true")
    except OSError:
        return False


def _font_urls(family, weight):
    if family == "NotoSansDevanagari":
        return [_GH.format(r="notofonts/devanagari", p="fonts/NotoSansDevanagari/hinted/ttf", n=family, w=weight),
                _GH.format(r="googlefonts/noto-fonts", p="hinted/ttf/NotoSansDevanagari", n=family, w=weight)]
    return [_GH.format(r="notofonts/latin-greek-cyrillic", p="fonts/NotoSans/hinted/ttf", n=family, w=weight),
            _GH.format(r="googlefonts/noto-fonts", p="hinted/ttf/NotoSans", n=family, w=weight)]


async def _font(family, weight):
    """Find a font in ./fonts or data/fonts, else download it once from GitHub."""
    name = f"{family}-{weight}.ttf"
    for d in (os.path.join(os.path.dirname(os.path.abspath(__file__)), "fonts"), FONT_DIR):
        if _font_ok(os.path.join(d, name)):
            return os.path.join(d, name)
    os.makedirs(FONT_DIR, exist_ok=True)
    async with httpx.AsyncClient(timeout=60, follow_redirects=True) as c:
        for url in _font_urls(family, weight):
            try:
                r = await c.get(url)
                if r.status_code == 200 and len(r.content) > 40000 and r.content[:4] in (b"\x00\x01\x00\x00", b"OTTO", b"true"):
                    p = os.path.join(FONT_DIR, name)
                    with open(p, "wb") as f:
                        f.write(r.content)
                    return p
            except Exception:
                log.warning("font download failed: %s", url)
    return None


async def pdf_fonts():
    dr, db, lr, lb = await asyncio.gather(_font("NotoSansDevanagari", "Regular"), _font("NotoSansDevanagari", "Bold"),
                                          _font("NotoSans", "Regular"), _font("NotoSans", "Bold"))
    if dr:
        return {"reg": dr, "bold": db or dr, "deva": True, "latin": (lr, lb or lr) if lr else None}
    if lr:
        return {"reg": lr, "bold": lb or lr, "deva": False, "latin": None}
    if os.path.exists(DEJAVU[0]):
        return {"reg": DEJAVU[0], "bold": DEJAVU[1] if os.path.exists(DEJAVU[1]) else DEJAVU[0], "deva": False, "latin": None}
    return {"reg": None, "bold": None, "deva": False, "latin": None}


def _render_pdf(quiz, mode, fonts, theme, made_with, total, use_latin):
    """Style-2 'Professional' layout: header, title card, 2-column questions, green answer / blue explanation boxes."""
    from fpdf import FPDF
    reg, bold = fonts.get("reg"), fonts.get("bold")
    core = reg is None
    acc = PDF_THEMES.get(theme or PDF_THEME, PDF_THEMES["kumkum"])
    ink, mut, exp_bg = (17, 24, 39), (107, 114, 128), (239, 246, 255)
    brand = PDF_BRAND
    shaping = False
    quiz_n = len(quiz["questions"])
    col_w, xs, y_max = 83.9, (17.1, 109.0), 274

    def T(s):
        s = EMOJI_RE.sub("", str(s))
        return s.encode("latin-1", "replace").decode("latin-1") if core else s

    if core:
        fam = "Helvetica"
    else:
        fam = "QLatin" if (use_latin and fonts.get("latin")) else "QDeva"

    class PDF(FPDF):
        def header(self):
            wm = T(trunc(brand.upper(), 28))
            size = 70
            self.set_font(fam, "B", size)
            w = self.get_string_width(wm)
            if w > 175:
                size = max(20, int(size * 175 / w))
                self.set_font(fam, "B", size)
                w = self.get_string_width(wm)
            with self.rotation(45, 105, 148.5):
                self.set_text_color(243, 244, 246)
                self.text(105 - w / 2, 148.5, wm)
            self.set_font(fam, "B", 9)
            self.set_text_color(*acc)
            self.set_xy(15, 6.3)
            self.cell(100, 5, T(trunc(brand, 40)), link=PDF_LINK or "")
            self.set_font(fam, "", 9)
            self.set_text_color(75, 85, 99)
            self.set_xy(95, 6.3)
            self.cell(100, 5, T(f"made with {made_with}" if made_with else ""), align="R")
            self.set_draw_color(*acc)
            self.set_line_width(0.5)
            self.line(15, 19.75, 40.4, 19.75)
            self.line(155.7, 19.75, 195, 19.75)
            self.set_y(22)

        def footer(self):
            self.set_draw_color(229, 231, 235)
            self.set_line_width(0.3)
            self.line(15, 277.15, 38.6, 277.15)
            self.line(177, 277.15, 195, 277.15)
            self.set_font(fam, "", 8.5)
            self.set_text_color(*mut)
            self.set_xy(15, 285)
            self.cell(90, 4, T(trunc(brand, 40)))
            self.set_font(fam, "B", 8.5)
            self.set_text_color(55, 65, 81)
            self.set_xy(105, 285)
            self.cell(90, 4, T(f"Page {self.page_no()} of {total or '?'}"), align="R")

    pdf = PDF(format="A4")
    pdf.set_margins(15, 15, 15)
    pdf.set_auto_page_break(False)
    if not core:
        if fam == "QLatin":
            pdf.add_font("QLatin", "", fonts["latin"][0])
            pdf.add_font("QLatin", "B", fonts["latin"][1])
        pdf.add_font("QDeva", "", reg)
        pdf.add_font("QDeva", "B", bold)
        if fam == "QLatin":
            pdf.set_fallback_fonts(["QDeva"])
        try:
            pdf.set_text_shaping(True)
            shaping = True
        except Exception:
            log.warning("text shaping unavailable (uharfbuzz missing?)")
    if not core and not shaping and any("\u0900" <= ch <= "\u097f" for x in quiz["questions"] for ch in x["q"]):
        raise RuntimeError("Hindi shaping engine (uharfbuzz) install nahi hai — requirements.txt me uharfbuzz zaroori hai.")

    def rrect(x, y, w, h, fill=None, border=None, lw=0.3, r=1.8):
        style = ("F" if fill else "") + ("D" if border else "")
        if fill:
            pdf.set_fill_color(*fill)
        if border:
            pdf.set_draw_color(*border)
            pdf.set_line_width(lw)
        try:
            pdf.rect(x, y, w, h, style=style, round_corners=True, corner_radius=r)
        except TypeError:
            pdf.rect(x, y, w, h, style=style)

    def banner(y, label):
        rrect(17.1, y, 175.8, 10.6, fill=acc, r=1.5)
        pdf.set_font(fam, "B", 14)
        pdf.set_text_color(255, 255, 255)
        pdf.set_xy(21, y + 2.0)
        pdf.cell(165, 6.6, T(label))

    def divider(top):
        pdf.set_draw_color(229, 231, 235)
        pdf.set_line_width(0.3)
        pdf.line(105, top, 105, y_max)

    def tx(x, y, w, text, size, bold_, color, lh, draw):
        pdf.set_font(fam, "B" if bold_ else "", size)
        h = pdf.multi_cell(w, lh, T(text), dry_run=True, output="HEIGHT")
        if draw:
            pdf.set_text_color(*color)
            pdf.set_xy(x, y)
            pdf.multi_cell(w, lh, T(text))
        return h

    def block(q, n, x, y, draw):
        w, cy = col_w, y
        pdf.set_font(fam, "B", 10)
        lab = f"Q{n}."
        lw = pdf.get_string_width(T(lab)) + 2.5
        if draw:
            pdf.set_text_color(*acc)
            pdf.set_xy(x, cy)
            pdf.cell(lw, 5.7, T(lab))
        h = tx(x + lw, cy, w - lw, q["q"], 10, True, ink, 5.7, draw)
        cy += max(h, 5.7) + 1.8
        for k, o in enumerate(q["options"]):
            ol = f"({LETTERS[k]})"
            pdf.set_font(fam, "B", 10)
            olw = pdf.get_string_width(T(ol)) + 1.8
            if draw:
                pdf.set_text_color(55, 65, 81)
                pdf.set_xy(x + 2.6, cy)
                pdf.cell(olw, 5.0, T(ol))
            oh = tx(x + 2.6 + olw, cy, w - 2.6 - olw, o, 10, False, (55, 65, 81), 5.0, draw)
            cy += max(oh, 5.0) + 1.6
        cy += 1.8
        if mode == "ans":
            a = f"({LETTERS[q['answer']]}) {q['options'][q['answer']]}"
            pdf.set_font(fam, "B", 9.5)
            alw = pdf.get_string_width("Ans:") + 2
            pdf.set_font(fam, "", 9.5)
            ah = pdf.multi_cell(w - 5 - alw, 4.4, T(a), dry_run=True, output="HEIGHT")
            bh = max(ah, 4.4) + 4.2
            if draw:
                rrect(x, cy, w, bh, fill=(236, 253, 245), r=1.2)
                pdf.set_fill_color(16, 185, 129)
                pdf.rect(x, cy, 0.9, bh, style="F")
                pdf.set_font(fam, "B", 9.5)
                pdf.set_text_color(6, 95, 70)
                pdf.set_xy(x + 3.4, cy + 2.1)
                pdf.cell(alw, 4.4, "Ans:")
                tx(x + 3.4 + alw, cy + 2.1, w - 5 - alw, a, 9.5, False, (6, 95, 70), 4.4, True)
            cy += bh + 1.6
            if q.get("exp"):
                eh = tx(x, cy, w - 6, q["exp"], 9.5, False, (55, 65, 81), 4.4, False)
                bh = eh + 10.3
                if draw:
                    rrect(x, cy, w, bh, fill=exp_bg, r=1.2)
                    pdf.set_fill_color(59, 130, 246)
                    pdf.rect(x, cy, 0.9, bh, style="F")
                    pdf.set_font(fam, "B", 9.5)
                    pdf.set_text_color(30, 64, 175)
                    pdf.set_xy(x + 3.4, cy + 2.1)
                    pdf.cell(w - 6, 4.4, "Explanation:")
                    tx(x + 3.4, cy + 6.6, w - 6, q["exp"], 9.5, False, (55, 65, 81), 4.4, True)
                cy += bh + 1.6
        cy += 1.6
        if draw:
            pdf.set_draw_color(209, 213, 219)
            pdf.set_line_width(0.25)
            pdf.set_dash_pattern(dash=1, gap=1)
            pdf.line(x, cy, x + w, cy)
            pdf.set_dash_pattern()
        return cy + 5.1 - y

    # ---- page 1: title card + banner ----
    pdf.add_page()
    pdf.set_font(fam, "B", 18)
    title = trunc(quiz["title"], 140)
    th = pdf.multi_cell(160, 8.6, T(title), dry_run=True, output="HEIGHT")
    card_h = th + 17.9
    rrect(17.1, 22.1, 175.8, card_h, fill=(248, 250, 252), border=acc, lw=0.5, r=2.5)
    pdf.set_text_color(*acc)
    pdf.set_xy(25, 27.6)
    pdf.multi_cell(160, 8.6, T(title), align="C")
    meta = [("Total Questions:", True), (f" {quiz_n}", False), ("     \u2022     " if not core else "   |   ", False),
            ("Format:", True), (f" {PDF_FORMAT[mode]}", False)]
    widths = []
    for t_, b_ in meta:
        pdf.set_font(fam, "B" if b_ is True and t_.endswith(":") else "", 10)
        widths.append(pdf.get_string_width(T(t_)))
    mx = 105 - sum(widths) / 2
    for (t_, b_), w_ in zip(meta, widths):
        pdf.set_font(fam, "B" if b_ is True and t_.endswith(":") else "", 10)
        pdf.set_text_color(75, 85, 99)
        pdf.set_xy(mx, 27.6 + th + 2.6)
        pdf.cell(w_ + 0.2, 5, T(t_))
        mx += w_
    by = 22.1 + card_h + 9.2
    banner(by, PDF_BANNER[mode])
    col_top = by + 10.6 + 5.3
    divider(col_top - 1)

    # ---- questions in two columns ----
    col, y = 0, col_top
    for n, q in enumerate(quiz["questions"], 1):
        h = block(q, n, xs[col], y, False)
        if y + h > y_max and y > col_top:
            if col == 0:
                col, y = 1, col_top
            else:
                pdf.add_page()
                col, y, col_top = 0, 21, 21
                divider(col_top)
        block(q, n, xs[col], y, True)
        y += h

    # ---- answer key page ----
    if mode == "key":
        pdf.add_page()
        banner(22, "ANSWER KEY")
        cols, w, row_y, i = 8, 175.8 / 8, 38, 0
        pdf.set_font(fam, "B", 10)
        pdf.set_draw_color(209, 213, 219)
        pdf.set_line_width(0.2)
        pdf.set_fill_color(*exp_bg)
        pdf.set_text_color(*ink)
        for n, q in enumerate(quiz["questions"], 1):
            if row_y > 272:
                pdf.add_page()
                row_y = 24
            pdf.set_xy(17.1 + (i % cols) * w, row_y)
            pdf.cell(w, 8, T(f"{n}. {LETTERS[q['answer']]}"), border=1, align="C", fill=True)
            i += 1
            if i % cols == 0:
                row_y += 8

    # ---- document information page ----
    pdf.add_page()
    banner(22, "DOCUMENT INFORMATION")
    info = [("Quiz ID:", quiz["_id"]), ("PDF Format:", f"{PDF_FORMAT[mode]} (Professional Template)"),
            ("Generated on:", f"{datetime.now(timezone.utc):%Y-%m-%d %H:%M:%S} UTC"), ("Generated by:", made_with or brand)]
    rrect(38.9, 46.5, 132.2, 40.2, fill=(248, 250, 252), border=(229, 231, 235), lw=0.3, r=1.5)
    pdf.set_fill_color(*acc)
    pdf.rect(38.9, 46.5, 1.2, 40.2, style="F")
    for i, (lab, val) in enumerate(info):
        pdf.set_font(fam, "B", 9.5)
        lw = pdf.get_string_width(T(lab)) + 2
        pdf.set_text_color(*ink)
        pdf.set_xy(45, 50.2 + i * 8.8)
        pdf.cell(lw, 6, T(lab))
        pdf.set_font(fam, "", 9.5)
        pdf.set_text_color(55, 65, 81)
        pdf.cell(120 - lw, 6, T(val))
    return bytes(pdf.output()), pdf.page_no()


def build_pdf(quiz, mode, fonts, theme=None, made_with=""):
    quiz = clean_quiz(quiz)
    attempts = [True, False] if fonts.get("latin") else [False]
    last = None
    for use_latin in attempts:
        try:
            _, pages = _render_pdf(quiz, mode, fonts, theme, made_with, None, use_latin)
            return _render_pdf(quiz, mode, fonts, theme, made_with, pages, use_latin)[0]
        except ImportError:
            raise
        except Exception as e:
            last = e
            log.warning("pdf render failed (latin=%s): %r", use_latin, e)
    raise last


async def send_pdf(bot, chat_id, quiz, mode, theme=None):
    note = await bot.send_message(chat_id, "⏳ PDF ban rahi hai…")
    try:
        fonts = await pdf_fonts()
        text = quiz["title"] + " ".join(x["q"] + " ".join(x["options"]) + x.get("exp", "") for x in quiz["questions"])
        if re.search(r"[\u0900-\u097F]", text) and not fonts["deva"]:
            raise RuntimeError("Hindi font nahi mila. Repo me fonts/NotoSansDevanagari-Regular.ttf aur -Bold.ttf daal dein.")
        data = await asyncio.to_thread(build_pdf, quiz, mode, fonts, theme, f"@{bot.username}")
        safe = re.sub(r"[^\w\-]+", "_", quiz["title"], flags=re.U).strip("_")[:40] or quiz["_id"]
        await bot.send_document(chat_id, io.BytesIO(data), filename=f"{safe}.pdf",
                                caption=f"📄 <b>{esc(trunc(quiz['title'], 100))}</b>\n<blockquote>{len(quiz['questions'])} questions • {PDF_MODES[mode]}</blockquote>")
        await note.delete()
    except ImportError:
        await note.edit_text("❌ <code>fpdf2</code> / <code>uharfbuzz</code> install nahi hain — requirements.txt se redeploy karein.")
    except Exception as e:
        log.exception("pdf failed")
        await note.edit_text("❌ " + esc(trunc(e, 350)))


def parse_mode_theme(args, default_mode=None):
    mode, theme = default_mode, None
    for a in args:
        a = a.lower()
        if a in PDF_MODES:
            mode = a
        elif a in PDF_THEMES:
            theme = a
            mode = mode or "ans"
    return mode, theme


@cmd("pdf")
async def pdf_cmd(update, context):
    quiz = await get_quiz(context.args[0]) if context.args else None
    if not quiz:
        return await say(update, "📄 <b>Quiz → PDF</b>\n<blockquote>/pdf quiz_id [ans|paper|key] [navy|blue|green|orange|purple|red|dark]</blockquote>")
    uid = update.effective_user.id
    if quiz["owner"] != uid and uid != OWNER_ID:
        return await say(update, "🔒 Sirf quiz creator PDF bana sakta hai.")
    mode, theme = parse_mode_theme(context.args[1:])
    if mode:
        return await send_pdf(context.bot, update.effective_chat.id, quiz, mode, theme)
    await say(update, f"📄 <b>{esc(quiz['title'])}</b>\nPDF ka type chunein:",
              reply_markup=Kb([[Btn(l, callback_data=f"pdf:{k}:{quiz['_id']}")] for k, l in PDF_MODES.items()]))


@cb(r"^pdf:")
async def pdf_callback(update, context):
    q = update.callback_query
    _, mode, qid = q.data.split(":")
    quiz = await owned_quiz(q, qid)
    if quiz and mode in PDF_MODES:
        await q.answer()
        await send_pdf(context.bot, q.message.chat.id, quiz, mode)


# ───────────────────────────── /ppt ─────────────────────────────
def build_pptx(quiz, mode="ans", theme=None):
    quiz = clean_quiz(quiz)
    from pptx import Presentation
    from pptx.dml.color import RGBColor
    from pptx.enum.shapes import MSO_SHAPE
    from pptx.enum.text import MSO_ANCHOR, PP_ALIGN
    from pptx.util import Inches, Pt
    W, H = 13.333, 7.5
    acc = PDF_THEMES.get(theme or PDF_THEME, PDF_THEMES["blue"])
    soft = tint(acc, 0.10)
    N, title = len(quiz["questions"]), quiz["title"]
    prs = Presentation()
    prs.slide_width, prs.slide_height = Inches(W), Inches(H)
    blank = prs.slide_layouts[6]

    def new_slide(bg):
        sl = prs.slides.add_slide(blank)
        sl.background.fill.solid()
        sl.background.fill.fore_color.rgb = RGBColor(*bg)
        return sl

    def rect(sl, x, y, w, h, fill, rounded=True):
        sh = sl.shapes.add_shape(MSO_SHAPE.ROUNDED_RECTANGLE if rounded else MSO_SHAPE.RECTANGLE,
                                 Inches(x), Inches(y), Inches(w), Inches(h))
        sh.fill.solid()
        sh.fill.fore_color.rgb = RGBColor(*fill)
        sh.line.fill.background()
        sh.shadow.inherit = False
        if rounded:
            sh.adjustments[0] = 0.12
        return sh

    def put(sh, s, size, color=(15, 23, 42), bold=False, align=PP_ALIGN.LEFT):
        tf = sh.text_frame
        tf.word_wrap = True
        tf.vertical_anchor = MSO_ANCHOR.MIDDLE
        tf.margin_left = tf.margin_right = Inches(0.25)
        tf.margin_top = tf.margin_bottom = Inches(0.05)
        p = tf.paragraphs[0]
        p.alignment = align
        r = p.add_run()
        r.text = s
        r.font.size = Pt(size)
        r.font.bold = bold
        r.font.color.rgb = RGBColor(*color)

    sl = new_slide(acc)
    tb = sl.shapes.add_textbox(Inches(1), Inches(2.0), Inches(W - 2), Inches(2.2))
    put(tb, trunc(title, 110), 44 if len(title) < 40 else 32, (255, 255, 255), True, PP_ALIGN.CENTER)
    tb = sl.shapes.add_textbox(Inches(1), Inches(4.4), Inches(W - 2), Inches(0.8))
    put(tb, f"{N} questions  •  {quiz.get('timer', 30)}s each  •  Negative {quiz.get('negative', 0):g}", 20, tint(acc, 0.35), False, PP_ALIGN.CENTER)
    tb = sl.shapes.add_textbox(Inches(1), Inches(6.5), Inches(W - 2), Inches(0.6))
    put(tb, PDF_BRAND, 16, (255, 255, 255), True, PP_ALIGN.CENTER)

    def qslide(n, q, reveal):
        sl = new_slide((248, 250, 252))
        bar = rect(sl, 0, 0, W, 0.9, acc, rounded=False)
        put(bar, f"Q {n} / {N}", 22, (255, 255, 255), True)
        tb = sl.shapes.add_textbox(Inches(7.3), Inches(0.12), Inches(5.7), Inches(0.66))
        put(tb, trunc(title, 50), 14, tint(acc, 0.35), False, PP_ALIGN.RIGHT)
        qb = rect(sl, 0.6, 1.2, W - 1.2, 1.9, (255, 255, 255))
        ln = len(q["q"])
        put(qb, q["q"], 32 if ln < 90 else 26 if ln < 180 else 20 if ln < 320 else 16, bold=True)
        exp = bool(reveal and q.get("exp"))
        top, bottom, gap = 3.35, (6.1 if exp else 7.1), 0.12
        cnt = len(q["options"])
        h = min(0.95, (bottom - top - gap * (cnt - 1)) / cnt)
        for k, o in enumerate(q["options"]):
            ok = reveal and k == q["answer"]
            fill = (209, 250, 229) if ok else ((241, 245, 249) if reveal else soft)
            sh = rect(sl, 0.6, top + k * (h + gap), W - 1.2, h, fill)
            fs = max(12, min(22 if len(o) < 70 else 17, int(h * 72 * 0.5)))
            put(sh, f"{LETTERS[k]}.   {o}", fs, (22, 101, 52) if ok else (15, 23, 42), ok)
        if exp:
            put(rect(sl, 0.6, 6.25, W - 1.2, 0.95, (254, 249, 195)), "Explanation: " + q["exp"], 15)
        sl.notes_slide.notes_text_frame.text = f"Answer: {LETTERS[q['answer']]}" + (f"\n{q['exp']}" if q.get("exp") else "")

    for n, q in enumerate(quiz["questions"], 1):
        qslide(n, q, False)
        if mode == "ans":
            qslide(n, q, True)
    sl = new_slide(acc)
    tb = sl.shapes.add_textbox(Inches(1), Inches(2.8), Inches(W - 2), Inches(1.6))
    put(tb, "Thank you!  Best of luck", 44, (255, 255, 255), True, PP_ALIGN.CENTER)
    buf = io.BytesIO()
    prs.save(buf)
    return buf.getvalue()


async def send_ppt(bot, chat_id, quiz, mode, theme=None):
    note = await bot.send_message(chat_id, "⏳ PPT ban rahi hai…")
    try:
        data = await asyncio.to_thread(build_pptx, quiz, mode, theme)
        safe = re.sub(r"[^\w\-]+", "_", quiz["title"], flags=re.U).strip("_")[:40] or quiz["_id"]
        await bot.send_document(chat_id, io.BytesIO(data), filename=f"{safe}.pptx",
                                caption=f"📊 <b>{esc(trunc(quiz['title'], 100))}</b>\n<blockquote>{len(quiz['questions'])} questions • "
                                        f"{'har question ke baad answer slide' if mode == 'ans' else 'sirf questions (answer speaker notes me)'}</blockquote>")
        await note.delete()
    except ImportError:
        await note.edit_text("❌ <code>python-pptx</code> install nahi hai — requirements.txt se redeploy karein.")
    except Exception as e:
        log.exception("ppt failed")
        await note.edit_text("❌ " + esc(trunc(e, 350)))


@cmd("ppt")
async def ppt_cmd(update, context):
    quiz = await get_quiz(context.args[0]) if context.args else None
    if not quiz:
        return await say(update, "📊 <b>Quiz → PowerPoint</b>\n<blockquote>/ppt quiz_id [ans|paper] [blue|green|orange|purple|red|dark]</blockquote>")
    uid = update.effective_user.id
    if quiz["owner"] != uid and uid != OWNER_ID:
        return await say(update, "🔒 Sirf quiz creator PPT bana sakta hai.")
    mode, theme = parse_mode_theme(context.args[1:], "ans")
    await send_ppt(context.bot, update.effective_chat.id, quiz, "paper" if mode == "paper" else "ans", theme)


@cb(r"^ppt:")
async def ppt_callback(update, context):
    q = update.callback_query
    _, mode, qid = q.data.split(":")
    quiz = await owned_quiz(q, qid)
    if quiz:
        await q.answer()
        await send_ppt(context.bot, q.message.chat.id, quiz, "paper" if mode == "paper" else "ans")


# ───────────────────────────── AI verify ─────────────────────────────
VERIFY_PENDING = {}


async def run_verify(context, uid, chat_id, quiz):
    bot = context.bot
    if not await use_limit(uid, "verify", 2, 15):
        return await bot.send_message(chat_id, "⛔ Aaj ki AI verify limit khatam (free 2/day, premium 15/day).")
    qs = quiz["questions"][:200]
    st = await bot.send_message(chat_id, f"🧠 <b>AI verify</b> chal raha hai… 0/{len(qs)}")
    fixes = []
    try:
        for start in range(0, len(qs), 20):
            listing = "\n\n".join(
                f"[{start + i + 1}] {x['q']}\n" + "\n".join(f"{LETTERS[k]}) {o}" for k, o in enumerate(x["options"])) +
                f"\nMarked answer: {LETTERS[x['answer']]}" for i, x in enumerate(qs[start:start + 20]))
            prompt = ("You are a strict exam fact-checker. For each numbered multiple-choice question below, check whether the marked answer is "
                      "factually correct. Return ONLY a JSON array containing an object for each question whose marked answer is WRONG: "
                      '{"n": question number, "correct": 0-based index of the right option, "why": "one short reason in the question\'s language"}. '
                      "If every marked answer is correct return []. Do not flag questions you are unsure about.\n\n" + listing)
            for it in parse_json(await gemini(uid, prompt, json_mode=True)):
                try:
                    n, c = int(it["n"]) - 1, int(it["correct"])
                except (KeyError, TypeError, ValueError):
                    continue
                if 0 <= n < len(qs) and 0 <= c < len(qs[n]["options"]) and c != qs[n]["answer"]:
                    fixes.append({"i": n, "new": c, "q": qs[n]["q"], "why": str(it.get("why", ""))[:200]})
            await st.edit_text(f"🧠 <b>AI verify</b> chal raha hai… {min(start + 20, len(qs))}/{len(qs)}")
    except Exception as e:
        await refund_limit(uid, "verify")
        return await st.edit_text("❌ " + esc(trunc(e, 300)))
    if not fixes:
        return await st.edit_text(f"✅ <b>{esc(quiz['title'])}</b>\n<blockquote>{len(qs)} questions check hue — sab answers sahi lag rahe hain.</blockquote>")
    tok = secrets.token_hex(4)
    VERIFY_PENDING[tok] = {"uid": uid, "qid": quiz["_id"], "fixes": fixes}
    blocks = []
    for f in fixes[:10]:
        x = qs[f["i"]]
        blocks.append(f"<blockquote><b>Q{f['i'] + 1}.</b> {esc(trunc(x['q'], 160))}\n❌ Marked: {LETTERS[x['answer']]}) {esc(trunc(x['options'][x['answer']], 60))}\n"
                      f"✅ AI: {LETTERS[f['new']]}) {esc(trunc(x['options'][f['new']], 60))}\n💡 <i>{esc(f['why'])}</i></blockquote>")
    more = f"\n<i>… aur {len(fixes) - 10} fixes</i>" if len(fixes) > 10 else ""
    await st.edit_text(f"🧠 <b>AI verify</b> — {len(fixes)} galat answers mile ({len(qs)} me se)\n\n" + "\n".join(blocks) + more +
                       "\n\n<i>AI bhi galti kar sakta hai — apply karne se pehle check kar lein.</i>",
                       reply_markup=Kb([[Btn(f"✅ Apply {len(fixes)} fixes", callback_data=f"verify_apply:{tok}"),
                                         Btn("✖️ Cancel", callback_data=f"verify_cancel:{tok}")]]))


@cmd("aiverify")
async def aiverify_cmd(update, context):
    quiz = await get_quiz(context.args[0]) if context.args else None
    if not quiz:
        return await say(update, "🧠 <b>AI Verify</b>\n<blockquote>/aiverify quiz_id — AI se answers check karwayein</blockquote>")
    uid = update.effective_user.id
    if quiz["owner"] != uid and uid != OWNER_ID:
        return await say(update, "🔒 Ye quiz aapki nahi hai.")
    await run_verify(context, uid, update.effective_chat.id, quiz)


@cb(r"^verify_(apply|cancel):")
async def verify_callback(update, context):
    q = update.callback_query
    act, tok = q.data.split(":")
    ent = VERIFY_PENDING.get(tok)
    if not ent or ent["uid"] != q.from_user.id:
        return await q.answer("Ye request aapki nahi / expire ho gayi.", show_alert=True)
    VERIFY_PENDING.pop(tok)
    await q.answer()
    if act == "verify_cancel":
        return await q.edit_message_text("✖️ Cancel ho gaya, koi change nahi hua.")
    quiz = await get_quiz(ent["qid"])
    done = 0
    for f in ent["fixes"]:
        if quiz and f["i"] < len(quiz["questions"]) and quiz["questions"][f["i"]]["q"] == f["q"]:
            quiz["questions"][f["i"]]["answer"] = f["new"]
            done += 1
    if quiz and done:
        await quizzes.put(quiz["_id"], {k: v for k, v in quiz.items() if k != "_id"})
    await q.edit_message_text(f"✅ <b>{done}</b> answers theek kar diye." + ("" if done == len(ent["fixes"]) else "\n<i>Kuch questions badal chuke the, wo skip hue.</i>"))


# ───────────────────────────── extra features: testseries / book / stickynotes / hw / nlmmap / chess ─────────────────────────────
KALAM_URLS = ["https://github.com/google/fonts/raw/main/ofl/kalam/Kalam-Regular.ttf",
              "https://github.com/google/fonts/raw/main/ofl/kalam/Kalam-Bold.ttf"]
CHESS_API_URL = os.getenv("CHESS_API_URL", "").rstrip("/")
NOTEBOOKLM_API_URL = os.getenv("NOTEBOOKLM_API_URL", "").rstrip("/")


async def kalam_font(bold=False):
    """Handwriting font (supports Devanagari). Falls back to Noto if download fails."""
    name = "Kalam-Bold.ttf" if bold else "Kalam-Regular.ttf"
    p = os.path.join(FONT_DIR, name)
    if _font_ok(p):
        return p
    os.makedirs(FONT_DIR, exist_ok=True)
    try:
        async with httpx.AsyncClient(timeout=60, follow_redirects=True) as c:
            r = await c.get(KALAM_URLS[1 if bold else 0])
        if r.status_code == 200 and r.content[:4] in (b"\x00\x01\x00\x00", b"OTTO", b"true"):
            with open(p, "wb") as f:
                f.write(r.content)
            return p
    except Exception:
        log.warning("kalam download failed")
    return None


def new_pdf(fonts, orient="P", kalam=None, kalam_b=None, fmt="A4"):
    from fpdf import FPDF
    reg, bold = fonts.get("reg"), fonts.get("bold")
    if not reg:
        raise RuntimeError("PDF font nahi mila. Repo me fonts/NotoSansDevanagari-Regular.ttf aur -Bold.ttf daal dein.")
    pdf = FPDF(orientation=orient, format=fmt)
    pdf.set_auto_page_break(True, 14)
    pdf.add_font("QX", "", reg)
    pdf.add_font("QX", "B", bold or reg)
    if kalam:
        pdf.add_font("QK", "", kalam)
        pdf.add_font("QK", "B", kalam_b or kalam)
    try:
        pdf.set_text_shaping(True)
    except Exception:
        log.warning("text shaping unavailable")
    return pdf


def clean_md(t):
    t = re.sub(r"[*_`#>]+", "", str(t))
    return latex_to_text(t).strip()


async def gjson(uid, prompt, **kw):
    return parse_json(await gemini(uid, prompt, json_mode=True, timeout=240, max_tokens=kw.pop("max_tokens", 30000), **kw))


def kv_flags(args):
    flags, rest = {}, []
    for a in args:
        m = re.match(r"^--?(\w+)[=:]?(.*)$", a)
        if m and not re.fullmatch(r"\d+", a):
            flags[m.group(1).lower()] = m.group(2)
        else:
            rest.append(a)
    return flags, rest


# ── /testseries ──
def build_testseries(quiz, fonts, minutes, neg, marks, brand):
    quiz = clean_quiz(quiz)
    qs = quiz["questions"]
    pdf = new_pdf(fonts)
    navy, ink = (110, 15, 30), (17, 24, 39)
    # cover
    pdf.add_page()
    pdf.set_fill_color(*navy)
    pdf.rect(0, 0, 210, 60, "F")
    pdf.set_text_color(255, 255, 255)
    pdf.set_font("QX", "B", 24)
    pdf.set_xy(15, 14)
    pdf.multi_cell(180, 11, quiz["title"], align="C")
    pdf.set_font("QX", "", 12)
    pdf.set_xy(15, 46)
    pdf.cell(180, 7, brand, align="C")
    pdf.set_text_color(*ink)
    pdf.set_xy(20, 75)
    rows = [("Total Questions", str(len(qs))), ("Time Allowed", f"{minutes} minutes"), ("Marks per Question", f"{marks:g}"),
            ("Negative Marking", f"-{neg:g}" if neg else "None"), ("Maximum Marks", f"{len(qs) * marks:g}")]
    for k, v in rows:
        pdf.set_font("QX", "B", 13)
        pdf.set_x(30)
        pdf.cell(70, 9, k)
        pdf.set_font("QX", "", 13)
        pdf.cell(70, 9, v, new_x="LMARGIN", new_y="NEXT")
    pdf.ln(8)
    pdf.set_font("QX", "B", 13)
    pdf.set_x(30)
    pdf.cell(0, 8, "Instructions / निर्देश", new_x="LMARGIN", new_y="NEXT")
    pdf.set_font("QX", "", 11)
    for t in ["Har prashn ke 4 vikalp hain, sirf ek sahi hai. / प्रत्येक प्रश्न का केवल एक सही उत्तर है।",
              "Uttar OMR sheet (last pages) par gola bharkar dein. / उत्तर OMR शीट पर भरें।",
              "Galat uttar par negative marking lagu hogi." if neg else "Negative marking nahi hai. / कोई नकारात्मक अंकन नहीं।"]:
        pdf.set_x(30)
        pdf.multi_cell(150, 6.5, "•  " + t, new_x="LMARGIN", new_y="NEXT")
    # questions (2 columns)
    pdf.add_page()
    colw, gap, x0 = 88, 6, 14
    col, y = 0, 16
    ymax = 280

    def head():
        pdf.set_font("QX", "B", 9)
        pdf.set_text_color(110, 110, 110)
        pdf.set_xy(14, 6)
        pdf.cell(130, 5, trunc(quiz["title"], 60))
        pdf.cell(66, 5, brand, align="R")
        pdf.set_draw_color(*navy)
        pdf.set_line_width(0.5)
        pdf.line(14, 12, 196, 12)
        pdf.set_text_color(*ink)

    head()
    pdf.line(x0 + colw + gap / 2, 14, x0 + colw + gap / 2, 284)
    for n, q in enumerate(qs, 1):
        block = [(f"Q{n}. {q['q']}", True)] + [(f"({LETTERS[k]}) {o}", False) for k, o in enumerate(q["options"])]
        est = sum(pdf.get_string_width(t) / (colw - 4) + 1 for t, _ in block) * 5.2 + 4
        if y + est > ymax:
            if col == 0:
                col, y = 1, 16
            else:
                pdf.add_page()
                head()
                pdf.line(x0 + colw + gap / 2, 14, x0 + colw + gap / 2, 284)
                col, y = 0, 16
        x = x0 + col * (colw + gap)
        for t, b in block:
            pdf.set_font("QX", "B" if b else "", 9.5)
            pdf.set_xy(x + (0 if b else 3), y)
            pdf.multi_cell(colw - (0 if b else 3), 5, t, new_x="LMARGIN", new_y="NEXT")
            y = pdf.get_y() + (0.8 if b else 0)
        y += 3
    # OMR
    pdf.add_page()
    pdf.set_font("QX", "B", 16)
    pdf.set_xy(14, 12)
    pdf.cell(182, 8, "OMR ANSWER SHEET", align="C", new_x="LMARGIN", new_y="NEXT")
    pdf.set_font("QX", "", 10)
    pdf.set_x(14)
    pdf.cell(182, 6, "Name: ____________________    Roll No: ____________    Date: ____________", align="C")
    per_col = 25
    ncols = max(1, -(-len(qs) // per_col))
    cw = 182 / min(ncols, 4)
    for n, q in enumerate(qs):
        c, r = divmod(n, per_col)
        pg_c = c % 4
        if c and pg_c == 0 and r == 0:
            pdf.add_page()
        x = 14 + pg_c * cw
        y = 36 + r * 9
        pdf.set_font("QX", "B", 9)
        pdf.set_xy(x, y - 2.5)
        pdf.cell(9, 5, str(n + 1), align="R")
        for k in range(len(q["options"])):
            cx = x + 15 + k * 8
            pdf.set_draw_color(*navy)
            pdf.set_line_width(0.3)
            pdf.ellipse(cx - 2.6, y - 2.6, 5.2, 5.2)
            pdf.set_font("QX", "", 6)
            pdf.set_xy(cx - 2.6, y - 1.6)
            pdf.cell(5.2, 3.2, LETTERS[k], align="C")
    # solutions
    pdf.add_page()
    pdf.set_font("QX", "B", 16)
    pdf.set_xy(14, 12)
    pdf.cell(182, 8, "ANSWER KEY & SOLUTIONS", align="C", new_x="LMARGIN", new_y="NEXT")
    pdf.ln(3)
    for n, q in enumerate(qs, 1):
        pdf.set_font("QX", "B", 10)
        pdf.set_x(14)
        pdf.multi_cell(182, 5.5, f"Q{n}. Ans: ({LETTERS[q['answer']]}) {q['options'][q['answer']]}", new_x="LMARGIN", new_y="NEXT")
        if q.get("exp"):
            pdf.set_font("QX", "", 9)
            pdf.set_text_color(37, 99, 235)
            pdf.set_x(18)
            pdf.multi_cell(178, 5, q["exp"], new_x="LMARGIN", new_y="NEXT")
            pdf.set_text_color(*ink)
        pdf.ln(1.5)
    return bytes(pdf.output())


@cmd("testseries")
async def testseries_cmd(update, context):
    flags, rest = kv_flags(context.args or [])
    quiz = await get_quiz(rest[0]) if rest else None
    if not quiz:
        return await say(update, "📘 <b>Test Series</b>\n<blockquote>/testseries quiz_id [--time=60] [--neg=0.25] [--marks=1]</blockquote>\n"
                                 "Mock exam booklet: cover, 2-column paper, OMR sheet aur answer key + solutions.")
    qn = len(quiz["questions"])

    def num(k, d):
        try:
            return float(flags.get(k) or d)
        except ValueError:
            return d
    minutes = int(num("time", max(10, round(qn * quiz.get("timer", 30) / 60))))
    note = await say(update, "⏳ Test series booklet ban rahi hai…")
    try:
        fonts = await pdf_fonts()
        data = await asyncio.to_thread(build_testseries, quiz, fonts, minutes, num("neg", float(quiz.get("negative") or 0)),
                                       num("marks", 1.0), PDF_BRAND)
        safe = re.sub(r"[^\w\-]+", "_", quiz["title"], flags=re.U).strip("_")[:40] or quiz["_id"]
        await context.bot.send_document(update.effective_chat.id, io.BytesIO(data), filename=f"TestSeries_{safe}.pdf",
                                        caption=f"📘 <b>{esc(trunc(quiz['title'], 100))}</b>\n<blockquote>{qn} questions • {minutes} min • OMR + solutions</blockquote>")
        await note.delete()
    except Exception as e:
        log.warning("testseries failed: %r", e)
        await note.edit_text("❌ " + esc(trunc(e, 300)))


# ── /book ──
async def wiki_image(query):
    try:
        async with httpx.AsyncClient(timeout=15, follow_redirects=True, headers={"User-Agent": "QuizBot/1.0"}) as c:
            r = await c.get("https://en.wikipedia.org/api/rest_v1/page/summary/" + query.replace(" ", "_"))
            src = (r.json().get("thumbnail") or {}).get("source") if r.status_code == 200 else None
            if src:
                img = await c.get(src)
                if img.status_code == 200 and len(img.content) > 2000:
                    return img.content
    except Exception:
        pass
    return None


def build_book(book, images, fonts, kalam, brand):
    pdf = new_pdf(fonts)
    navy, ink = (110, 15, 30), (17, 24, 39)
    pdf.add_page()
    pdf.set_fill_color(*navy)
    pdf.rect(0, 0, 210, 297, "F")
    pdf.set_text_color(255, 255, 255)
    pdf.set_font("QX", "B", 30)
    pdf.set_xy(20, 90)
    pdf.multi_cell(170, 14, clean_md(book.get("title", "Study Book")), align="C", new_x="LMARGIN", new_y="NEXT")
    pdf.set_font("QX", "", 14)
    pdf.set_x(20)
    pdf.multi_cell(170, 8, clean_md(book.get("subtitle", "")), align="C", new_x="LMARGIN", new_y="NEXT")
    pdf.set_xy(20, 260)
    pdf.set_font("QX", "", 11)
    pdf.cell(170, 6, brand, align="C")
    pdf.set_text_color(*ink)
    pdf.add_page()  # page 2 = contents
    toc_page = pdf.page
    starts = []
    for i, ch in enumerate(book.get("chapters", []), 1):
        pdf.add_page()
        starts.append((i, clean_md(ch.get("title", "")), pdf.page))
        pdf.set_font("QX", "B", 20)
        pdf.set_text_color(*navy)
        pdf.multi_cell(0, 10, f"Chapter {i}: {clean_md(ch.get('title', ''))}", new_x="LMARGIN", new_y="NEXT")
        pdf.set_draw_color(*navy)
        pdf.line(pdf.l_margin, pdf.get_y(), 196, pdf.get_y())
        pdf.ln(3)
        pdf.set_text_color(*ink)
        img = images.get(i - 1)
        if img:
            try:
                pdf.image(io.BytesIO(img), x=130, w=60)
            except Exception:
                pass
        if ch.get("summary"):
            pdf.set_font("QX", "", 10.5)
            pdf.set_text_color(90, 90, 90)
            pdf.multi_cell(0, 6, clean_md(ch["summary"]), new_x="LMARGIN", new_y="NEXT")
            pdf.set_text_color(*ink)
            pdf.ln(2)
        for sec in ch.get("sections", []):
            pdf.set_font("QX", "B", 13)
            pdf.set_text_color(37, 99, 235)
            pdf.multi_cell(0, 8, clean_md(sec.get("heading", "")), new_x="LMARGIN", new_y="NEXT")
            pdf.set_text_color(*ink)
            pdf.set_font("QX", "", 10.5)
            if sec.get("text"):
                pdf.multi_cell(0, 6, clean_md(sec["text"]), new_x="LMARGIN", new_y="NEXT")
            for p in sec.get("points", []) or []:
                pdf.set_x(pdf.l_margin + 4)
                pdf.multi_cell(0, 6, "•  " + clean_md(p), new_x="LMARGIN", new_y="NEXT")
            tb = sec.get("table")
            if tb and tb.get("header") and tb.get("rows"):
                pdf.ln(1)
                try:
                    with pdf.table(text_align="LEFT", line_height=6) as t:
                        r = t.row()
                        pdf.set_font("QX", "B", 10)
                        for h in tb["header"]:
                            r.cell(clean_md(h))
                        pdf.set_font("QX", "", 10)
                        for row in tb["rows"]:
                            r = t.row()
                            for c_ in row:
                                r.cell(clean_md(c_))
                except Exception:
                    for row in [tb["header"]] + tb["rows"]:
                        pdf.multi_cell(0, 6, "  |  ".join(clean_md(x) for x in row), new_x="LMARGIN", new_y="NEXT")
            pdf.ln(2)
    last = pdf.page
    pdf.page = toc_page  # go back to the reserved contents page
    pdf.set_xy(20, 25)
    pdf.set_font("QX", "B", 22)
    pdf.set_text_color(*navy)
    pdf.cell(0, 12, "Index / अनुक्रमणिका", new_x="LMARGIN", new_y="NEXT")
    pdf.ln(4)
    pdf.set_text_color(*ink)
    for i, t, pg in starts:
        pdf.set_x(20)
        pdf.set_font("QX", "", 12)
        pdf.cell(150, 9, f"{i}.  {trunc(t, 70)}")
        pdf.cell(20, 9, str(pg), align="R", new_x="LMARGIN", new_y="NEXT")
    pdf.page = last
    return bytes(pdf.output())


@cmd("book")
async def book_cmd(update, context):
    topic = " ".join(context.args or []).strip()
    if not topic:
        return await say(update, "📚 <b>Study Book</b>\n<blockquote>/book &lt;topic&gt;\nUdaharan: /book Indian Constitution</blockquote>")
    uid = update.effective_user.id
    if not await use_limit(uid, "book", 1, 5):
        return await say(update, "Aaj ki /book limit khatam (free 1/day, premium 5/day).")
    note = await say(update, "📚 Book likhi ja rahi hai… <i>(2–4 minute lag sakte hain)</i>")
    try:
        prompt = (f"Write a concise study book on: {topic}. Language: same as the topic (Hindi in Devanagari if the topic is Hindi, else English). "
                  'Return ONLY JSON: {"title":str,"subtitle":str,"chapters":[{"title":str,"summary":str,"image_query":"a Wikipedia article title for one relevant photo or null",'
                  '"sections":[{"heading":str,"text":str,"points":[str],"table":{"header":[str],"rows":[[str]]} or null}]}]}. '
                  "Exactly 6 chapters, 2-3 sections each, each text 80-140 words. Plain text only: no markdown, no LaTeX (use unicode like ², °, ½). Factually accurate.")
        book = await gjson(uid, prompt)
        if isinstance(book, list):
            book = {"title": topic, "chapters": book}
        chs = book.get("chapters", [])[:10]
        imgs = await asyncio.gather(*[wiki_image(c["image_query"]) if c.get("image_query") else asyncio.sleep(0) for c in chs])
        images = {i: v for i, v in enumerate(imgs) if isinstance(v, (bytes, bytearray))}
        book["chapters"] = chs
        fonts = await pdf_fonts()
        data = await asyncio.to_thread(build_book, book, images, fonts, None, PDF_BRAND)
        safe = re.sub(r"[^\w\-]+", "_", topic, flags=re.U).strip("_")[:40] or "book"
        await context.bot.send_document(update.effective_chat.id, io.BytesIO(data), filename=f"Book_{safe}.pdf",
                                        caption=f"📚 <b>{esc(trunc(clean_md(book.get('title', topic)), 100))}</b>\n<blockquote>{len(chs)} chapters • {len(images)} photos</blockquote>")
        await note.delete()
    except Exception as e:
        await refund_limit(uid, "book")
        log.warning("book failed: %r", e)
        await note.edit_text("❌ " + esc(trunc(e, 300)))


# ── /stickynotes (poster style: title banner, 8 pastel notes around a hub, footer) ──
NOTE_COLORS = [(255, 205, 210), (187, 222, 251), (209, 196, 233), (200, 230, 201),
               (197, 207, 240), (255, 205, 210), (255, 214, 190), (209, 196, 233)]
NOTE_SLOTS = [(8, 70, 62, 54, -1.2), (74, 68, 62, 54, 0.6), (140, 70, 62, 54, 1.2),
              (8, 128, 62, 48, 0.8), (140, 128, 62, 48, -0.8),
              (8, 182, 62, 56, 0.9), (74, 184, 62, 54, -0.7), (140, 182, 62, 56, -1.0)]


def build_stickyboard(data, fonts, kalam, kalam_b, handle):
    import math
    W, H = 210, 262
    pdf = new_pdf(fonts, "P", kalam, kalam_b, fmt=(W, H))
    pdf.set_auto_page_break(False)
    pdf.add_page()
    fam = "QK" if kalam else "QX"
    ink = (28, 28, 30)
    pdf.set_fill_color(251, 246, 238)
    pdf.rect(0, 0, W, H, "F")

    def fit(text, w, h, style, smax, smin, lhk=0.5):
        s = smax
        while True:
            pdf.set_font(fam, style, s)
            lines = pdf.multi_cell(w, s * lhk, text, dry_run=True, output="LINES")
            if len(lines) * s * lhk <= h or s <= smin:
                return s, s * lhk
            s -= 0.5

    def star(cx, cy, r, col):
        pts = []
        for i in range(10):
            a = math.pi / 2 + i * math.pi / 5
            rr = r if i % 2 == 0 else r * 0.45
            pts.append((cx + rr * math.cos(a), cy - rr * math.sin(a)))
        pdf.set_fill_color(*col)
        pdf.polygon(pts, style="F")

    # title banner
    pdf.set_fill_color(255, 214, 140)
    pdf.rect(12, 9, 186, 42, "F", round_corners=True, corner_radius=6)
    pdf.set_fill_color(255, 232, 170)
    pdf.rect(40, 12, 150, 36, "F", round_corners=True, corner_radius=6)
    title = clean_md(data.get("title", ""))
    s, lh = fit(title, 170, 36, "B", 30, 16)
    pdf.set_text_color(*ink)
    pdf.set_xy(20, 13)
    pdf.multi_cell(170, lh, title, align="C", new_x="LMARGIN", new_y="NEXT")
    for (sx, sy, sr, sc) in [(10, 26, 4, (250, 200, 80)), (203, 16, 3, (250, 200, 80)), (200, 44, 3.5, (120, 190, 230)), (16, 56, 2.5, (240, 150, 170))]:
        star(sx, sy, sr, sc)
    # subtitle with highlighter strip
    sub = clean_md(data.get("subtitle", ""))
    if sub:
        s, lh = fit(sub, 180, 8, "", 13, 8)
        pdf.set_font(fam, "", s)
        sw = min(pdf.get_string_width(sub) + 10, 186)
        pdf.set_fill_color(255, 233, 130)
        pdf.rect((W - sw) / 2, 54, sw, 9, "F", round_corners=True, corner_radius=2)
        pdf.set_xy(10, 55.2)
        pdf.cell(190, 6.5, sub, align="C")

    def note(slot, col, ttl, points):
        x, y, w, h, ang = slot
        with pdf.rotation(ang, x + w / 2, y + h / 2):
            pdf.set_fill_color(222, 214, 202)
            pdf.rect(x + 1.2, y + 1.8, w, h, "F")
            pdf.set_fill_color(*col)
            pdf.rect(x, y, w, h, "F")
            ttl = clean_md(ttl)
            s, lh = fit(ttl, w - 8, 12, "B", 12.5, 8.5)
            pdf.set_text_color(*ink)
            pdf.set_xy(x + 4, y + 4)
            pdf.multi_cell(w - 8, lh, ttl, align="C", new_x="LMARGIN", new_y="NEXT")
            uy = pdf.get_y() + 0.6
            pdf.set_draw_color(235, 130, 150)
            pdf.set_line_width(0.5)
            pdf.line(x + 8, uy, x + w - 8, uy)
            body = "\n".join("• " + clean_md(p) for p in (points or [])[:4])
            area = y + h - 3 - (uy + 2.5)
            s, lh = fit(body, w - 9, area, "", 10.5, 6)
            pdf.set_xy(x + 4.5, uy + 2.5)
            pdf.multi_cell(w - 9, lh, body, new_x="LMARGIN", new_y="NEXT")
            with pdf.local_context(fill_opacity=0.7):
                with pdf.rotation(-5, x + w / 2, y):
                    pdf.set_fill_color(205, 190, 150)
                    pdf.rect(x + w / 2 - 9, y - 3, 18, 6, "F")

    notes = (data.get("notes") or [])[:8]
    hub = (105.0, 153.0)
    for i, n in enumerate(notes):
        note(NOTE_SLOTS[i], NOTE_COLORS[i], n.get("title", ""), n.get("points", []))
    # hub
    pdf.set_fill_color(255, 255, 255)
    pdf.set_draw_color(240, 180, 80)
    pdf.set_line_width(1.2)
    pdf.ellipse(hub[0] - 19, hub[1] - 19, 38, 38, style="DF")
    star(hub[0], hub[1] - 11, 4.5, (245, 170, 40))
    ctr = clean_md(data.get("center", ""))
    s, lh = fit(ctr, 30, 20, "B", 14, 8)
    pdf.set_text_color(*ink)
    pdf.set_xy(hub[0] - 15, hub[1] - 5)
    pdf.multi_cell(30, lh, ctr, align="C", new_x="LMARGIN", new_y="NEXT")
    # arrows hub -> notes
    pdf.set_draw_color(60, 60, 60)
    pdf.set_line_width(0.5)
    for i in range(len(notes)):
        x, y, w, h, _ = NOTE_SLOTS[i]
        nc = (x + w / 2, y + h / 2)
        dx, dy = hub[0] - nc[0], hub[1] - nc[1]
        t = min((w / 2) / abs(dx) if dx else 9e9, (h / 2) / abs(dy) if dy else 9e9)
        ln = math.hypot(dx, dy)
        ux, uy_ = dx / ln, dy / ln
        tip = (nc[0] + dx * t + ux * 1.6, nc[1] + dy * t + uy_ * 1.6)
        st = (hub[0] - ux * 21, hub[1] - uy_ * 21)
        vx, vy = tip[0] - st[0], tip[1] - st[1]
        vl = math.hypot(vx, vy) or 1
        vx, vy = vx / vl, vy / vl
        pdf.line(st[0], st[1], tip[0] - vx * 3, tip[1] - vy * 3)
        px, py = -vy, vx
        pdf.set_fill_color(60, 60, 60)
        pdf.polygon([tip, (tip[0] - vx * 3.4 + px * 1.7, tip[1] - vy * 3.4 + py * 1.7),
                     (tip[0] - vx * 3.4 - px * 1.7, tip[1] - vy * 3.4 - py * 1.7)], style="F")
    # footer
    foot = clean_md(data.get("footer", ""))
    pdf.set_fill_color(255, 226, 120)
    pdf.rect(10, 243, 134, 12, "F", round_corners=True, corner_radius=2)
    s, lh = fit(foot, 128, 8, "B", 14, 8)
    pdf.set_font(fam, "B", s)
    pdf.set_text_color(*ink)
    pdf.set_xy(13, 245.2)
    pdf.cell(128, 8, foot, align="C")
    pdf.set_font(fam, "", 9)
    pdf.set_xy(148, 242)
    pdf.cell(54, 5, "Study Today / Quick Revision", align="R")
    pdf.set_font(fam, "B", 12)
    pdf.set_xy(148, 248)
    pdf.cell(54, 6, handle, align="R")
    return bytes(pdf.output())


def pdf_to_png(data, dpi=170):
    try:
        import fitz  # PyMuPDF
        doc = fitz.open(stream=data, filetype="pdf")
        return doc[0].get_pixmap(dpi=dpi).tobytes("png")
    except Exception as e:
        log.warning("pdf->png failed: %r", e)
        return None


@cmd("stickynotes")
async def stickynotes_cmd(update, context):
    topic = " ".join(context.args or []).strip()
    if not topic:
        return await say(update, "🗒 <b>Sticky Notes</b>\n<blockquote>/stickynotes &lt;topic&gt;</blockquote>Poster-style revision sheet: 8 rangeen sticky notes.")
    uid = update.effective_user.id
    note = await say(update, "🗒 Sticky notes ban rahe hain…")
    try:
        prompt = (f"Create an exam-revision poster on: {topic}. Language: same as the topic (Hindi in Devanagari if Hindi). Return ONLY JSON: "
                  '{"title":str (max 60 chars),"subtitle":str (max 60 chars),"center":str (max 16 chars, the core keyword),'
                  '"footer":str (short motivating line, max 45 chars),"notes":[{"title":str (max 26 chars),"points":[str]}]}. '
                  "Exactly 8 notes in logical order (introduction/key facts first, then details, then quick revision/exam tips). "
                  "Each note has 2-3 points, each point under 100 characters, factual and exam-oriented. "
                  "Plain text only: no markdown, no LaTeX (use unicode like ², °, ½). If unsure of a fact, leave it out.")
        nj = await gjson(uid, prompt)
        if isinstance(nj, list):
            nj = {"title": topic, "notes": nj}
        fonts = await pdf_fonts()
        k, kb = await asyncio.gather(kalam_font(), kalam_font(True))
        handle = "@" + (context.bot.username or "freepyquizbot")
        data = await asyncio.to_thread(build_stickyboard, nj, fonts, k, kb, handle)
        png = await asyncio.to_thread(pdf_to_png, data)
        cap = f"🗒 <b>{esc(trunc(topic, 100))}</b>"
        chat = update.effective_chat.id
        if png:
            await context.bot.send_photo(chat, io.BytesIO(png), caption=cap)
        await context.bot.send_document(chat, io.BytesIO(data), filename="sticky_notes.pdf", caption=None if png else cap)
        await note.delete()
    except Exception as e:
        log.warning("stickynotes failed: %r", e)
        await note.edit_text("❌ " + esc(trunc(e, 300)))


# ── /hw (handwritten notebook page) ──
@cmd("hw")
async def hw_cmd(update, context):
    topic = " ".join(context.args or []).strip()
    if not topic:
        return await say(update, "✍️ <b>Handwritten Notes</b>\n<blockquote>/hw &lt;topic&gt;</blockquote>Ruled notebook page, neeli syahi me.")
    uid = update.effective_user.id
    note = await say(update, "✍️ Notebook page likh raha hoon…")
    try:
        text = await gemini(uid, f"Write neat exam-revision notes on: {topic}. Same language as the topic. 18-26 short lines: a title line, then points. "
                                 "Plain text only (no markdown, no LaTeX; use unicode like x², √, °). One idea per line.", max_tokens=3000)
        lines = [clean_md(re.sub(r"^\s*[-•*\d.)]+\s*", "• ", l)) for l in text.splitlines() if l.strip()]
        fonts = await pdf_fonts()
        k, kb = await asyncio.gather(kalam_font(), kalam_font(True))

        def render():
            from fpdf import FPDF

            class NB(FPDF):
                def header(s):
                    s.set_draw_color(170, 200, 235)
                    s.set_line_width(0.2)
                    for yy in range(28, 290, 9):
                        s.line(0, yy, 210, yy)
                    s.set_draw_color(230, 90, 90)
                    s.line(22, 0, 22, 297)
            pdf = NB(format="A4")
            pdf.set_auto_page_break(True, 12)
            f_reg, f_b = (k, kb or k) if k else (fonts["reg"], fonts["bold"])
            pdf.add_font("QK", "", f_reg)
            pdf.add_font("QK", "B", f_b)
            try:
                pdf.set_text_shaping(True)
            except Exception:
                pass
            pdf.add_page()
            pdf.set_text_color(20, 40, 150)
            pdf.set_xy(26, 19)
            pdf.set_font("QK", "B", 16)
            pdf.cell(170, 9, trunc(clean_md(lines[0]) if lines else topic, 60))
            pdf.set_font("QK", "", 13)
            y = 28
            for ln in lines[1:]:
                for part in (pdf.multi_cell(170, 9, ln, dry_run=True, output="LINES") or [ln]):
                    if y > 282:
                        pdf.add_page()
                        y = 28
                    pdf.set_xy(26, y - 7)
                    pdf.cell(170, 9, part.strip())
                    y += 9
            return bytes(pdf.output())
        data = await asyncio.to_thread(render)
        await context.bot.send_document(update.effective_chat.id, io.BytesIO(data), filename="handwritten_notes.pdf",
                                        caption=f"✍️ <b>{esc(trunc(topic, 100))}</b>")
        await note.delete()
    except Exception as e:
        log.warning("hw failed: %r", e)
        await note.edit_text("❌ " + esc(trunc(e, 300)))


# ── /nlmmap (mind map / infographic) ──
@cmd("nlmmap")
async def nlmmap_cmd(update, context):
    m = update.effective_message
    src = m.reply_to_message
    uid = update.effective_user.id
    args = " ".join(context.args or [])
    url = (re.search(r"https?://\S+", args) or re.search(r"https?://\S+", (src.text or src.caption or "") if src else ""))
    doc = src.document if src and src.document and (src.document.mime_type or "").endswith("pdf") else None
    if not (url or doc or args.strip()):
        return await say(update, "🧠 <b>Mind Map</b>\n<blockquote>/nlmmap &lt;link | topic&gt;\nYa kisi PDF par reply karke /nlmmap</blockquote>")
    note = await say(update, "🧠 Mind map ban raha hai…")
    try:
        ask = ('Create a mind map. Return ONLY JSON: {"center":str,"branches":[{"title":str,"leaves":[str]}]} with 6-8 branches, 3-5 short leaves each '
               "(under 60 chars). Same language as the source. Plain text only, no LaTeX.")
        parts = []
        if doc:
            if doc.file_size and doc.file_size > 10 * 1024 * 1024:
                raise RuntimeError("PDF 10 MB se chhoti honi chahiye.")
            f = await context.bot.get_file(doc.file_id)
            parts.append({"inline_data": {"mime_type": "application/pdf", "data": base64.b64encode(bytes(await f.download_as_bytearray())).decode()}})
        elif url:
            async with httpx.AsyncClient(timeout=30, follow_redirects=True, headers={"User-Agent": "Mozilla/5.0"}) as c:
                r = await c.get(url.group(0).rstrip(").,"))
            parts.append({"text": "SOURCE:\n" + html_text(r.text)[:30000]})
        else:
            parts.append({"text": "TOPIC: " + args})
        parts.append({"text": ask})
        data = parse_json(await gemini(uid, parts=parts, json_mode=True, timeout=240))
        fonts = await pdf_fonts()

        def render():
            pdf = new_pdf(fonts, "L")
            pdf.add_page()
            cx, cy = 148.5, 105
            br = data.get("branches", [])[:8]
            half = (len(br) + 1) // 2
            pal = [(37, 99, 235), (22, 163, 74), (234, 88, 12), (124, 58, 237), (220, 38, 38), (8, 145, 178), (202, 138, 4), (190, 24, 93)]
            pdf.set_fill_color(30, 58, 138)
            pdf.rect(cx - 30, cy - 10, 60, 20, "F", round_corners=True, corner_radius=4)
            pdf.set_text_color(255, 255, 255)
            pdf.set_font("QX", "B", 11)
            pdf.set_xy(cx - 28, cy - 7)
            pdf.multi_cell(56, 5, trunc(clean_md(data.get("center", "")), 40), align="C")
            for i, b in enumerate(br):
                side, idx = (0, i) if i < half else (1, i - half)
                cnt = half if side == 0 else len(br) - half
                bh = 190 / max(cnt, 1)
                by = 10 + idx * bh
                bx = 8 if side == 0 else 190
                col = pal[i % len(pal)]
                pdf.set_draw_color(*col)
                pdf.set_line_width(0.8)
                ex = bx + 99 if side == 0 else bx
                pdf.line(cx + (-30 if side == 0 else 30), cy, ex, by + bh / 2 - 2)
                pdf.set_fill_color(*col)
                pdf.rect(bx, by, 99 - 8 * 0, 8, "F", round_corners=True, corner_radius=2)
                pdf.set_text_color(255, 255, 255)
                pdf.set_font("QX", "B", 9.5)
                pdf.set_xy(bx + 2, by + 1.2)
                pdf.cell(95, 5.5, trunc(clean_md(b.get("title", "")), 46))
                pdf.set_text_color(30, 30, 30)
                pdf.set_font("QX", "", 8)
                ly = by + 9.5
                for lf in b.get("leaves", [])[:4]:
                    pdf.set_xy(bx + 3, ly)
                    pdf.cell(93, 4, "• " + trunc(clean_md(lf), 62))
                    ly += 4.2
            return bytes(pdf.output())
        out = await asyncio.to_thread(render)
        await context.bot.send_document(update.effective_chat.id, io.BytesIO(out), filename="mindmap.pdf", caption="🧠 Mind map")
        await note.delete()
    except Exception as e:
        log.warning("nlmmap failed: %r", e)
        await note.edit_text("❌ " + esc(trunc(e, 300)))


# ── /migrate (this port is MongoDB-only) ──
@cmd("migrate")
@owner_only
async def migrate_cmd(update, context):
    await say(update, "✅ Ye port seedha MongoDB use karta hai — migration ki zaroorat nahi. Data safe rakhne ke liye /backup chalayein.")


# ── inline chess ──
async def chess_chosen_cb(update, context):
    r = update.chosen_inline_result
    if not (CHESS_API_URL and r.result_id.startswith("chess_")):
        return
    try:
        async with httpx.AsyncClient(timeout=10) as c:
            await c.post(CHESS_API_URL + "/api/create_game", json={"game_id": r.result_id, "user_id": r.from_user.id,
                                                                    "name": r.from_user.first_name})
    except Exception:
        log.warning("chess backend notify failed")


# ───────────────────────────── quiz from URL (/url or just send a link) ─────────────────────────────
URL_ONLY = re.compile(r"^https?://\S+$")
URL_ANY = re.compile(r"https?://[^\s<>\"']+")
_QK = ("question", "q", "ques", "que", "question_text", "questionText", "text", "statement", "title")
_AK = ("answer", "correct", "correctAnswer", "correct_answer", "correct_option", "correctOption", "ans", "right",
       "correctIndex", "correct_index", "right_answer", "correctOptionIndex", "answerIndex", "answer_index")
_EK = ("exp", "explanation", "solution", "sol", "expl", "explain", "rationale", "answer_explanation")
_LETTER_SETS = [("a", "b", "c", "d", "e"), ("A", "B", "C", "D", "E"), ("option_a", "option_b", "option_c", "option_d", "option_e"),
                ("opt_a", "opt_b", "opt_c", "opt_d", "opt_e"), ("optionA", "optionB", "optionC", "optionD", "optionE"),
                ("option1", "option2", "option3", "option4", "option5"), ("opt1", "opt2", "opt3", "opt4", "opt5"),
                ("op1", "op2", "op3", "op4", "op5"), ("option_1", "option_2", "option_3", "option_4", "option_5")]


def _txt(x):
    if isinstance(x, dict):
        x = next((x[k] for k in ("text", "option", "label", "value", "name", "title") if k in x), "")
    return html_text(x) if x is not None else ""


def _opts_of(d):
    for k in ("options", "opts", "choices", "answers", "option_list", "alternatives", "optionsList"):
        v = d.get(k)
        if isinstance(v, list) and len(v) >= 2:
            return [_txt(o) for o in v]
        if isinstance(v, dict) and len(v) >= 2:
            return [_txt(o) for o in v.values()]
    for ks in _LETTER_SETS:
        vals = [d[k] for k in ks if k in d and d[k] not in (None, "")]
        if len(vals) >= 2:
            return [_txt(v) for v in vals]
    return None


def _norm_item(d):
    if not isinstance(d, dict):
        return None
    d = hindi_variant(d)
    opts = _opts_of(d)
    q = next((d[k] for k in _QK if isinstance(d.get(k), (str, int)) and str(d.get(k)).strip()), None)
    if not opts or q is None:
        return None
    akey = next((k for k in _AK if k in d and d[k] is not None and d[k] != ""), None)
    exp = next((d[k] for k in _EK if d.get(k)), "")
    return {"q": _NUM_PREFIX.sub("", html_text(q), count=1), "opts": opts, "a": d.get(akey) if akey else None,
            "akey": akey or "", "exp": short_exp(exp if isinstance(exp, str) else _txt(exp))}


def _items_to_qs(items):
    nums = [int(i["a"]) for i in items if isinstance(i["a"], (int, float)) and not isinstance(i["a"], bool)
            or (isinstance(i["a"], str) and i["a"].strip().isdigit())]
    zero_based = any("index" in i["akey"].lower() for i in items) or 0 in nums
    out = []
    for i in items:
        a, opts, idx = i["a"], i["opts"], None
        if isinstance(a, bool):
            idx = None
        elif isinstance(a, (int, float)) or (isinstance(a, str) and a.strip().isdigit()):
            idx = int(a) - (0 if zero_based else 1)
        elif isinstance(a, str):
            s = a.strip()
            if re.fullmatch(r"\(?[A-Ja-j]\)?", s):
                idx = ord(s.strip("()").upper()) - 65
            else:
                idx = next((k for k, o in enumerate(opts) if o.strip() == html_text(s).strip()), None)
        if idx is None:
            continue
        nq = norm_q({"q": i["q"], "options": opts, "answer": idx, "exp": i["exp"]})
        if nq:
            out.append(nq)
    return out


def _find_lists(o, out, depth=0):
    if depth > 8:
        return
    if isinstance(o, list):
        if len(o) >= 2 and all(isinstance(x, dict) for x in o[:5]):
            out.append(o)
        for x in o[:50]:
            _find_lists(x, out, depth + 1)
    elif isinstance(o, dict):
        for v in o.values():
            _find_lists(v, out, depth + 1)


def json_to_qs(obj):
    lists = []
    _find_lists(obj, lists)
    best = []
    for lst in lists:
        items = [x for x in (_norm_item(d) for d in lst) if x]
        if len(items) >= max(2, int(len(lst) * 0.6)):
            qs = _items_to_qs(items)
            if (hi_count(qs), len(qs)) > (hi_count(best), len(best)):
                best = qs
    return best


def scan_html_json(text):
    """Find question lists inside <script> blobs (JSON, JSON.parse('...'), or JS assignments)."""
    dec = json.JSONDecoder()
    for m in re.finditer(r"<script[^>]*>(.*?)</script>", text, re.S | re.I):
        body = m.group(1).strip()
        if len(body) < 40:
            continue
        cands = []
        try:
            cands.append(json.loads(body))
        except ValueError:
            pass
        for jm in re.finditer(r"JSON\.parse\(\s*(['\"`])(.*?)(?<!\\)\1\s*\)", body, re.S):
            raw = jm.group(2)
            for attempt in (raw, None):
                try:
                    cands.append(json.loads(raw if attempt is not None else
                                            bytes(raw, "utf-8").decode("unicode_escape").encode("latin-1").decode("utf-8")))
                    break
                except Exception:
                    continue
        for n, mm in enumerate(re.finditer(r"[=:]\s*(?=[\[{])", body)):
            if n > 400:
                break
            try:
                obj, _ = dec.raw_decode(body, mm.end())
            except ValueError:
                continue
            if isinstance(obj, (list, dict)) and len(json.dumps(obj, ensure_ascii=False)) > 200:
                cands.append(obj)
        for c in cands:
            qs = json_to_qs(c)
            if qs:
                return qs
    return []


async def url_is_safe(url):
    import ipaddress
    from urllib.parse import urlparse
    host = urlparse(url).hostname
    if not host or urlparse(url).scheme not in ("http", "https"):
        return False
    try:
        infos = await asyncio.get_running_loop().getaddrinfo(host, None)
        for i in infos:
            ip = ipaddress.ip_address(i[4][0])
            if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved or ip.is_multicast:
                return False
    except Exception:
        return False
    return True


async def http_get(url, max_mb=8):
    from urllib.parse import urljoin
    async with httpx.AsyncClient(timeout=60, follow_redirects=False, headers={"User-Agent": "Mozilla/5.0 (QuizBot)"}) as c:
        for _ in range(5):
            if not await url_is_safe(url):
                raise RuntimeError("Ye link allowed nahi hai (private/invalid address).")
            r = await c.get(url)
            if r.status_code in (301, 302, 303, 307, 308) and r.headers.get("location"):
                url = urljoin(url, r.headers["location"])
                continue
            break
    if r.status_code != 200:
        raise RuntimeError(f"Link khul nahi raha (HTTP {r.status_code}).")
    if len(r.content) > max_mb * 1024 * 1024:
        raise RuntimeError("Page bahut bada hai.")
    return r


async def probe_apis(url, text):
    from urllib.parse import urljoin, urlparse
    u = urlparse(url)
    origin = f"{u.scheme}://{u.netloc}"
    qid = u.path.rstrip("/").split("/")[-1]
    cands = []
    for m in re.finditer(r"fetch\(\s*([`'\"])(.+?)\1", text):
        p = m.group(2)
        if "${" in p:
            p = re.sub(r"\$\{[^}]*\}", qid, p)
        cands.append(urljoin(url, p))
    for m in re.finditer(r"""["'`](/(?:api|quiz|data|get)[^"'`\s]*)["'`]""", text):
        cands.append(urljoin(url, re.sub(r"\$\{[^}]*\}", qid, m.group(1))))
    cands += [f"{origin}/api/quiz/{qid}", f"{origin}/api/play/{qid}", f"{origin}/api/quizzes/{qid}", f"{origin}/api/get_quiz/{qid}",
              f"{origin}/quiz/{qid}.json", f"{origin}/api/quiz?id={qid}", f"{origin}/api/data/{qid}"]
    seen = []
    for c in cands:
        if c not in seen and urlparse(c).netloc == u.netloc and c != url:
            seen.append(c)
    for c in seen[:10]:
        try:
            r = await http_get(c)
            qs = json_to_qs(r.json())
        except Exception:
            continue
        if qs:
            return qs
    return []


async def gemini_extract_qs(uid, parts):
    prompt = ("Extract every multiple-choice question that is literally present in the given content. Return ONLY JSON: "
              '[{"q":str,"options":[str],"answer":int (0-based index of the correct option),"exp":str}]. '
              "Keep the original language. Extract ONLY questions written in Hindi (Devanagari); skip English-only questions. "
              "Do not invent questions or answers; if the correct answer is not shown, "
              "skip that question. If there are no questions, return []. Plain text only, no LaTeX.")
    out = parse_json(await gemini(uid, parts=parts + [{"text": prompt}], json_mode=True, timeout=300, max_tokens=60000))
    if isinstance(out, dict):
        out = next((v for v in out.values() if isinstance(v, list)), [])
    return [q for q in (norm_q(d) for d in out if isinstance(d, dict)) if q]


_DEVA = re.compile(r"[\u0900-\u097F]")
_LATIN = re.compile(r"[A-Za-z]")
_EN_PAREN = re.compile(r"\s*[\(\[](?![^)\]]*[\u0900-\u097F])[^)\]]*[A-Za-z]{3,}[^)\]]*[\)\]]")
_SPLIT = re.compile(r"\s*(?:\n+|\s//\s|\s/\s|\s\|\s)\s*")
_HI_DICT_KEYS = ("hi", "hin", "hindi", "Hindi", "HI", "hi_IN", "hi-IN")
_HI_SUFFIX = re.compile(r"(.+?)(?:_hi|_hin|_hindi|Hi|Hindi)$")
_HI_PREFIX = re.compile(r"(?:hi_|hin_|hindi_)(.+)$")


def hindi_only(t):
    """Bilingual text me se English hissa hatata hai (alag line, '/', '|' ya (English) bracket)."""
    if not isinstance(t, str) or not _DEVA.search(t) or not _LATIN.search(t):
        return t
    t2 = _EN_PAREN.sub("", t)
    keep = [x for x in _SPLIT.split(t2) if _DEVA.search(x)]
    return (" ".join(keep).strip() or t2.strip() or t)


def hindi_clean(q):
    return {**q, "q": hindi_only(q.get("q", "")), "options": [hindi_only(o) for o in q.get("options", [])],
            "exp": hindi_only(q.get("exp", ""))}


def hindi_variant(d):
    """Item me Hindi version (nested 'hi': {...} ya q_hi / hindi_q jaise keys) ho to wahi use karo."""
    for k in _HI_DICT_KEYS:
        if isinstance(d.get(k), dict):
            return {**d, **d[k]}
    out = dict(d)
    for k, v in d.items():
        if v in (None, "", [], {}):
            continue
        m = _HI_SUFFIX.fullmatch(k) or _HI_PREFIX.fullmatch(k)
        if m and not k.lower() in ("hi", "hin", "hindi"):
            out[m.group(1)] = v
    return out


def hi_count(qs):
    return sum(1 for q in qs if is_hindi_q(hindi_clean(q)))


def is_hindi_q(q, min_ratio=0.4):
    """True agar sawaal ka text mukhya roop se Hindi (Devanagari) me hai."""
    t = q.get("q", "")
    d, l = len(_DEVA.findall(t)), len(_LATIN.findall(t))
    return d >= 3 and d / (d + l) >= min_ratio


async def qs_from_url(uid, url):
    """Sirf Hindi questions return karta hai. Returns (title, questions, source, skipped_non_hindi)."""
    title, qs, src = await _qs_from_url_raw(uid, url)
    qs = [hindi_clean(q) for q in qs]
    hi = [q for q in qs if is_hindi_q(q)]
    return title, hi, src, len(qs) - len(hi)


async def _qs_from_url_raw(uid, url):
    """Returns (title, questions, source) where source tells how they were found."""
    r = await http_get(url)
    ctype = r.headers.get("content-type", "").lower()
    if "pdf" in ctype:
        qs = await gemini_extract_qs(uid, [{"inline_data": {"mime_type": "application/pdf", "data": base64.b64encode(r.content).decode()}}])
        return "PDF Quiz", qs, "ai"
    if "json" in ctype:
        qs = json_to_qs(r.json())
        return "Quiz", qs, "json"
    text = r.text
    m = re.search(r"<title[^>]*>(.*?)</title>", text, re.S | re.I)
    title = trunc(html_text(m.group(1)), 100) if m else "Web Quiz"
    t2, qs = html_to_qs(text)
    if qs:
        return t2 or title, qs, "html"
    qs = scan_html_json(text)
    if qs:
        return title, qs, "script"
    qs = await probe_apis(url, text)
    if qs:
        return title, qs, "api"
    clean = re.sub(r"<style.*?</style>|<svg.*?</svg>", "", text, flags=re.S | re.I)
    qs = await gemini_extract_qs(uid, [{"text": "PAGE SOURCE:\n" + clean[:300000]}])
    return title, qs, "ai"


async def url_import(update, context, url):
    m, uid = update.effective_message, update.effective_user.id
    wait = await m.reply_text("🪔 लिंक से प्रश्न निकाल रहा हूँ… 🙏")
    try:
        title, qs, src, skipped = await qs_from_url(uid, url.rstrip(").,"))
    except Exception as e:
        log.warning("url import failed: %r", e)
        return await wait.edit_text("❌ " + esc(trunc(e, 300)))
    if not qs and skipped:
        return await wait.edit_text(f"❌ Is link me {skipped} questions mile, par koi bhi Hindi me nahi tha.")
    if not qs:
        return await wait.edit_text("❌ Is link me quiz questions nahi mile.\n<i>Page ko JS se load hone wale questions ki wajah se dikhna band ho sakta hai — "
                                    "uska HTML file download karke bot ko bhej dein.</i>")
    quiz = await save_quiz(uid, title, qs[:500], 30)
    how = {"html": "HTML", "script": "page data", "api": "page API", "json": "JSON", "ai": "AI"}.get(src, src)
    await wait.edit_text(f"🪷 <b>{len(qs[:500])} हिंदी प्रश्न आयात हुए ({how}) — क्विज़ तैयार है! 🙏</b>\n"
                         + (f"<i>{skipped} गैर-हिंदी प्रश्न छोड़ दिए गए।</i>\n" if skipped else "") + "\n" + quiz_card(quiz),
                         reply_markup=card_kb(quiz["_id"], context.bot.username))


@cmd("url", "fromurl", "urlquiz")
async def url_cmd(update, context):
    m = update.effective_message
    blob = " ".join(context.args or []) + " " + ((m.reply_to_message.text or m.reply_to_message.caption or "") if m.reply_to_message else "")
    mt = URL_ANY.search(blob)
    if not mt:
        return await say(update, "🔗 <b>Link → Quiz</b>\n<blockquote>/url &lt;quiz ya test ka link&gt;</blockquote>\n"
                                 "Private chat me sirf link bhejne se bhi quiz ban jayegi.")
    await url_import(update, context, mt.group(0))


# ───────────────────────────── not-ported stubs ─────────────────────────────
async def not_ported(update, context):
    name = (update.effective_message.text or "/").split()[0].split("@")[0]
    await say(update, f"🚧 <code>{esc(name)}</code> is deployment me available nahi hai (ye external service/userbot/ffmpeg maangta hai).")


HANDLERS.append(CommandHandler(["video", "clone", "upload"], not_ported))


# ───────────────────────────── owner / admin ─────────────────────────────
@cmd("top")
@owner_only
async def top_cmd(update, context):
    cnt = Counter(q["owner"] for q in await quizzes.find())
    lines = []
    for n, (uid, c) in enumerate(cnt.most_common(10), 1):
        u = await users.get(uid)
        lines.append(f"{n}. {esc((u or {}).get('name', uid))} (<code>{uid}</code>) — {c}")
    await say(update, "🏅 <b>Top creators</b>\n" + ("\n".join(lines) or "—"))


@cmd("best")
@owner_only
async def best_cmd(update, context):
    rows = sorted(await quizzes.find(), key=lambda q: -q.get("attempts", 0))[:25]
    await say(update, "🔥 <b>Most attempted</b>\n" + "\n".join(f"{n}. {esc(trunc(q['title'], 35))} — {q.get('attempts', 0)} (<code>{q['_id']}</code>)" for n, q in enumerate(rows, 1)))


@cmd("status")
@owner_only
async def status_cmd(update, context):
    counts = {c.name: await c.count() for c in (quizzes, users, groups, attempts, schedules, premium, banned)}
    await say(update, "🖥 <b>Status</b>\n" + "\n".join(f"• {k}: {v}" for k, v in counts.items()) +
              f"\n• running sessions: {len(SESSIONS)}\n• storage: {'MongoDB' if _mongo is not None else 'JSON files'}")


def bar(p):
    n = round(p / 10)
    return "█" * n + "░" * (10 - n)


@cmd("ping")
@owner_only
async def ping_cmd(update, context):
    t = time.perf_counter()
    await context.bot.get_me()
    tg = (time.perf_counter() - t) * 1000
    db = 0.0
    if _mongo_client is not None:
        t = time.perf_counter()
        await _mongo_client.admin.command("ping")
        db = (time.perf_counter() - t) * 1000
    cpu = await asyncio.to_thread(psutil.cpu_percent, 0.3)
    vm = psutil.virtual_memory()
    rss = psutil.Process().memory_info().rss / 1048576
    up = int(time.time() - START_TS)
    await say(update, f"🏓 <b>Pong</b>\nCPU {bar(cpu)} {cpu:.0f}%\nRAM {bar(vm.percent)} {vm.percent:.0f}% (bot {rss:.0f} MB)\n"
                      f"Telegram: {tg:.0f} ms\nDB: {db:.0f} ms\nUptime: {up // 86400}d {up % 86400 // 3600}h {up % 3600 // 60}m")


@cmd("backup")
@owner_only
async def backup_cmd(update, context):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        for c in ALL_COLS:
            z.writestr(f"{c.name}.json", json.dumps(await c.find(), ensure_ascii=False, default=str))
    buf.seek(0)
    await update.effective_message.reply_document(buf, filename=f"backup_{datetime.now(IST):%Y%m%d_%H%M}.zip")


@cmd("restore")
@owner_only
async def restore_cmd(update, context):
    src = update.effective_message.reply_to_message
    if not src or not src.document:
        return await say(update, "Backup zip par reply karke /restore bhejein.")
    data = bytes(await (await src.document.get_file()).download_as_bytearray())
    by_name, total = {c.name: c for c in ALL_COLS}, 0
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        for name in z.namelist():
            col = by_name.get(name.removesuffix(".json"))
            if not col:
                continue
            for d in json.loads(z.read(name)):
                await col.put(d["_id"], {k: v for k, v in d.items() if k != "_id"})
                total += 1
    await say(update, f"✅ {total} documents restore hue.")


@cmd("addauth")
@owner_only
async def addauth_cmd(update, context):
    if not context.args or not context.args[0].lstrip("-").isdigit():
        return await say(update, "Usage: <code>/addauth user_id</code>")
    await premium.put(int(context.args[0]), {"ts": now()})
    await say(update, "✅ Premium diya.")


@cmd("rmauth")
@owner_only
async def rmauth_cmd(update, context):
    if context.args and context.args[0].isdigit():
        await premium.delete(int(context.args[0]))
        await say(update, "✅ Premium hata diya.")


@cmd("ban")
@owner_only
async def ban_cmd(update, context):
    if not context.args or not context.args[0].isdigit():
        return await say(update, "Usage: <code>/ban uid [reason]</code>")
    uid = int(context.args[0])
    await banned.put(uid, {"reason": " ".join(context.args[1:]), "ts": now()})
    BANNED.add(uid)
    await say(update, f"🚫 {uid} banned.")


@cmd("unban")
@owner_only
async def unban_cmd(update, context):
    if context.args and context.args[0].isdigit():
        await banned.delete(int(context.args[0]))
        BANNED.discard(int(context.args[0]))
        await say(update, "✅ Unbanned.")


@cmd("deleteall")
@owner_only
async def deleteall_cmd(update, context):
    if not context.args or not context.args[0].isdigit():
        return await say(update, "Usage: <code>/deleteall user_id</code>")
    n = await quizzes.delete_many({"owner": int(context.args[0])})
    await say(update, f"🗑 {n} quizzes delete hui.")


@cmd("broadcast")
@owner_only
async def broadcast_cmd(update, context):
    src = update.effective_message.reply_to_message
    text = " ".join(context.args)
    if not src and not text:
        return await say(update, "Usage: <code>/broadcast message</code> ya kisi message par reply karein.")
    status = await say(update, "📣 Broadcast shuru…")

    async def run():
        ok = bad = 0
        for u in await users.find():
            try:
                if src:
                    await src.copy(u["_id"])
                else:
                    await context.bot.send_message(u["_id"], text, parse_mode=None)
                ok += 1
            except RetryAfter as e:
                await asyncio.sleep(e.retry_after + 1)
            except TelegramError:
                bad += 1
            await asyncio.sleep(0.05)
        await status.edit_text(f"📣 Done. ✅ {ok} • ❌ {bad}")
    context.application.create_task(run())


async def trash_view():
    rows = sorted(await quizzes.find(), key=lambda q: -len(q["questions"]))[:10]
    kb = [[Btn(f"🗑 {trunc(q['title'], 22)} ({len(q['questions'])}Q)", callback_data=f"trash_del:{q['_id']}")] for q in rows]
    kb.append([Btn("🔄 Refresh", callback_data="trash_refresh")])
    return "🗑 <b>Trash candidates</b> (most questions)", Kb(kb)


@cmd("trash")
@owner_only
async def trash_cmd(update, context):
    t, kb = await trash_view()
    await say(update, t, reply_markup=kb)


@cb(r"^trash_(del:|refresh)")
async def trash_cb(update, context):
    q = update.callback_query
    if q.from_user.id != OWNER_ID:
        return await q.answer()
    if q.data.startswith("trash_del:"):
        await quizzes.delete(q.data.split(":")[1])
        await q.answer("Deleted")
    else:
        await q.answer("Refreshed")
    t, kb = await trash_view()
    await q.edit_message_text(t, reply_markup=kb)


# ───────────────────────────── inline queries ─────────────────────────────
async def inline_cb(update, context):
    iq = update.inline_query
    q, bu, res = iq.query.strip(), context.bot.username, []
    if q.lower().startswith("solve "):
        question = q[6:].strip()
        if question:
            tok = secrets.token_hex(6)
            INLINE_SOLVE[tok] = (question, time.time(), iq.from_user.id)
            for k in [k for k, v in INLINE_SOLVE.items() if time.time() - v[1] > INLINE_TTL]:
                INLINE_SOLVE.pop(k, None)
            res.append(InlineQueryResultArticle(
                id=tok, title="✨ Solve with Gemini", description=trunc(question, 80),
                input_message_content=InputTextMessageContent(f"❓ {esc(question)}"),
                reply_markup=Kb([[Btn("✨ Solve with Gemini", callback_data=f"solve:inline:{tok}")]])))
    elif q.lower().startswith("chess"):
        gid = "chess_" + secrets.token_hex(6)
        res.append(InlineQueryResultArticle(
            id=gid, title="♟ Chess Match", description="Dost ko chess ke liye challenge karein",
            input_message_content=InputTextMessageContent(f"♟ <b>{esc(iq.from_user.first_name)}</b> ne chess challenge bheja hai!"),
            reply_markup=Kb([[Btn("♟ Join Game", url=f"https://t.me/{bu}/app?startapp={gid}")]])))
    else:
        found = []
        if re.fullmatch(r"[a-z0-9]{6,12}", q.lower()):
            quiz = await get_quiz(q)
            found = [quiz] if quiz else []
        elif not q:
            found = await quizzes.find({"owner": iq.from_user.id}, sort=("created", -1), limit=10)
        for quiz in found:
            res.append(InlineQueryResultArticle(
                id=quiz["_id"], title=quiz["title"], description=f"{len(quiz['questions'])} questions • {quiz.get('timer', 30)}s",
                input_message_content=InputTextMessageContent(quiz_card(quiz)), reply_markup=card_kb(quiz["_id"], bu)))
    await iq.answer(res, cache_time=5, is_personal=True)


# ───────────────────────────── chat member tracking ─────────────────────────────
async def my_chat_member_cb(update, context):
    ev = update.my_chat_member
    chat = ev.chat
    if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP):
        return
    old, new = ev.old_chat_member.status, ev.new_chat_member.status
    gone = {"left", "kicked"}
    if new in gone:
        await groups.delete(chat.id)
        return await cleanup_group_quiz_sessions(context, chat.id)
    if old in gone and new in ("member", "administrator"):
        is_new = await groups.get(chat.id) is None
        try:
            count = await context.bot.get_chat_member_count(chat.id)
        except TelegramError:
            count = 0
        link = ("@" + chat.username) if chat.username else "N/A"
        if link == "N/A":
            try:
                link = await context.bot.export_chat_invite_link(chat.id)
            except TelegramError:
                pass
        await groups.put(chat.id, {"title": chat.title, "type": chat.type, "added_by": ev.from_user.id, "members": count, "ts": now()})
        if is_new and OWNER_ID:
            await context.bot.send_message(OWNER_ID, f"➕ <b>Bot added to a group</b>\n📛 {esc(chat.title)}\n🆔 <code>{chat.id}</code> ({chat.type})\n"
                                                      f"🔗 {esc(link)}\n👤 {esc(uname(ev.from_user))} (<code>{ev.from_user.id}</code>)\n👥 {compact(count)} members")


# ───────────────────────────── gate / errors / boot ─────────────────────────────
FSUB_OK = {}      # uid -> ts (pichhli successful check; 10 min cache)


async def fsub_missing(bot, uid):
    """Wo channels jo user ne join nahi kiye. Check fail ho (bot admin nahi) to us channel ko skip karta hai."""
    if not FSUB_ON or uid == OWNER_ID:
        return []
    if now() - FSUB_OK.get(uid, 0) < 600:
        return []
    miss = []
    for name, un in FSUB_CHANNELS:
        try:
            m = await bot.get_chat_member("@" + un, uid)
            if m.status in ("left", "kicked") or (m.status == "restricted" and not m.is_member):
                miss.append((name, un))
        except TelegramError as e:
            log.error("force-sub check fail @%s (bot ko channel me admin banayein): %r", un, e)
    if not miss:
        FSUB_OK[uid] = now()
    return miss


def fsub_kb(miss):
    rows = [[Btn("📢 " + name, url=f"https://t.me/{un}")] for name, un in miss]
    rows.append([Btn("🪷 मैंने जुड़ाव कर लिया", callback_data="fsub:check")])
    return Kb(rows)


FSUB_TEXT = ("🕉 <b>॥ श्रीपदम सदा सहायते ॥</b>\n" + DIVIDER + "\n\n"
             "🙏 <b>साधक, बॉट का उपयोग करने से पहले हमारे पावन चैनलों से जुड़ें।</b>\n"
             "<blockquote>बिना जुड़े आप न क्विज़ दे सकते हैं, न /create कर सकते हैं।</blockquote>\n"
             "🪔 जुड़ने के बाद <b>🪷 मैंने जुड़ाव कर लिया</b> बटन दबाएँ।")


@cb(r"^fsub:check$")
async def fsub_check_cb(update, context):
    q = update.callback_query
    FSUB_OK.pop(q.from_user.id, None)
    miss = await fsub_missing(context.bot, q.from_user.id)
    if miss:
        await q.answer("🥀 अभी जुड़ाव बाकी है: " + ", ".join(n for n, _ in miss), show_alert=True)
        try:
            await q.edit_message_reply_markup(reply_markup=fsub_kb(miss))
        except TelegramError:
            pass
        return
    await q.answer("🪷 सत्यापन हो गया! 🙏", show_alert=True)
    try:
        await q.edit_message_text("🪷 <b>॥ सत्यापन सम्पन्न ॥</b>\n🙏 अब आप बॉट का उपयोग कर सकते हैं — /start या /create भेजें।")
    except TelegramError:
        pass


async def fsub_gate(update, context):
    """Non-member ko roke. Allowed: /start (bina payload), /help, fsub button, group ke normal messages."""
    u = update.effective_user
    if not FSUB_ON or not u or u.is_bot or u.id == OWNER_ID:
        return
    m, q, chat = update.message, update.callback_query, update.effective_chat
    if not (m or q or update.inline_query or update.poll_answer):
        return
    if q and (q.data or "").startswith("fsub:"):
        return
    if m:
        txt = (m.text or m.caption or "").strip()
        is_cmd = txt.startswith("/")
        if is_cmd:
            parts = txt.split()
            c = parts[0][1:].split("@")[0].lower()
            if c == "help" or (c == "start" and len(parts) == 1):
                return
        elif chat.type != ChatType.PRIVATE:
            return                       # group ki normal chat ko na roke
    miss = await fsub_missing(context.bot, u.id)
    if not miss:
        return
    if q:
        await q.answer("🔱 पहले दोनों चैनल जुड़ें। 🙏", show_alert=True)
        try:
            await context.bot.send_message(u.id, FSUB_TEXT, reply_markup=fsub_kb(miss))
        except TelegramError:
            pass
    elif update.inline_query:
        await update.inline_query.answer([], cache_time=5, is_personal=True,
                                         button=InlineQueryResultsButton(text="🔱 पहले चैनल जुड़ें", start_parameter="fsub"))
    elif update.poll_answer:
        try:
            await context.bot.send_message(u.id, FSUB_TEXT, reply_markup=fsub_kb(miss))
        except TelegramError:
            pass
    elif m:
        await m.reply_text(FSUB_TEXT, reply_markup=fsub_kb(miss))
    raise ApplicationHandlerStop


async def ban_gate(update, context):
    u = update.effective_user
    if not u:
        return
    if u.id in BANNED and u.id != OWNER_ID:
        if update.callback_query:
            await update.callback_query.answer("🚫 Aap banned hain.", show_alert=True)
        elif update.effective_message and update.effective_chat.type == ChatType.PRIVATE:
            await update.effective_message.reply_text("🚫 Aap is bot se banned hain.")
        raise ApplicationHandlerStop
    chat = update.effective_chat
    if chat and chat.type == ChatType.PRIVATE and u.id not in SEEN and not u.is_bot:
        SEEN.add(u.id)
        try:
            await users.put(u.id, {"name": uname(u), "username": u.username, "ts": now()})
        except Exception:
            SEEN.discard(u.id)
            log.exception("user save failed")
    await fsub_gate(update, context)


async def on_error(update, context):
    log.error("handler error", exc_info=context.error)


async def keepalive(context):
    try:
        async with httpx.AsyncClient(timeout=15) as c:
            await c.get(BASE_URL)
    except Exception:
        pass


USER_CMDS = [("start", "Home menu"), ("create", "Naya quiz banayein"), ("myquizzes", "Meri quizzes"), ("manage", "Quizzes manage"),
             ("edit", "Quiz edit"), ("take", "DM me quiz khelein"), ("post", "Quiz card"), ("leaderboard", "Leaderboard"),
             ("aiquiz", "AI quiz"), ("aitxt", "AI txt quiz"), ("solve", "Question solve"), ("search", "Web search"),
             ("summary", "Topic summary"), ("mistakes", "Galtiyan revise"), ("weakness", "Weakness analysis"),
             ("html", "HTML quiz export"), ("pdf", "Quiz ka PDF"), ("ppt", "Quiz ka PPT"), ("aiverify", "AI answer check"), ("yt2notes", "YouTube se notes"), ("url", "Link se quiz"), ("testseries", "Mock test booklet"), ("book", "Study book PDF"),
             ("stickynotes", "Sticky notes"), ("hw", "Handwritten notes"), ("nlmmap", "Mind map"), ("help", "Help"), ("cancel", "Cancel")]
GROUP_CMDS = [("start", "Quiz start (/start id)"), ("pause", "Quiz pause"), ("resume", "Quiz resume"), ("fast", "Timer kam"),
              ("slow", "Timer zyada"), ("midresult", "Mid results on/off"), ("schedule", "Quiz schedule"),
              ("listschedule", "Schedules"), ("rmschedule", "Schedule hatayein"), ("finish", "Quiz band + result"),
              ("leaderboard", "Leaderboard"), ("help", "Help")]
OWNER_CMDS = USER_CMDS + [("top", "Top creators"), ("best", "Top quizzes"), ("status", "Status"), ("ping", "Ping"),
                          ("backup", "Backup"), ("restore", "Restore"), ("addauth", "Premium add"), ("rmauth", "Premium remove"),
                          ("ban", "Ban"), ("unban", "Unban"), ("deleteall", "Delete user quizzes"), ("broadcast", "Broadcast"),
                          ("trash", "Trash")]


async def post_init(app):
    for d in await banned.find():
        BANNED.add(d["_id"])
    for d in await schedules.find():
        if d["when"] > now():
            app.job_queue.run_once(run_scheduled, datetime.fromtimestamp(d["when"], timezone.utc), data=d["_id"], name=f"sched:{d['_id']}")
        else:
            await schedules.delete(d["_id"])
    try:
        await app.bot.set_my_commands([BotCommand(c, d) for c, d in USER_CMDS])
        await app.bot.set_my_commands([BotCommand(c, d) for c, d in GROUP_CMDS], scope=BotCommandScopeAllGroupChats())
        if OWNER_ID:
            await app.bot.set_my_commands([BotCommand(c, d) for c, d in OWNER_CMDS], scope=BotCommandScopeChat(OWNER_ID))
    except TelegramError:
        log.exception("set_my_commands failed")
    if BASE_URL and KEEPALIVE:
        app.job_queue.run_repeating(keepalive, interval=600, first=120)


def main():
    app = (ApplicationBuilder().token(BOT_TOKEN)
           .defaults(Defaults(parse_mode=ParseMode.HTML, link_preview_options=LinkPreviewOptions(is_disabled=True)))
           .concurrent_updates(True).post_init(post_init).build())
    app.add_handler(TypeHandler(Update, ban_gate), group=-1)
    for h in HANDLERS:
        app.add_handler(h)
    app.add_handler(PollAnswerHandler(poll_answer_cb))
    app.add_handler(InlineQueryHandler(inline_cb))
    app.add_handler(ChosenInlineResultHandler(chess_chosen_cb))
    app.add_handler(ChatMemberHandler(my_chat_member_cb, ChatMemberHandler.MY_CHAT_MEMBER))
    app.add_handler(MessageHandler((filters.TEXT | filters.POLL | filters.Document.ALL) & ~filters.COMMAND, flow_router))
    app.add_error_handler(on_error)
    if BASE_URL:
        path = hashlib.sha256(("path" + BOT_TOKEN).encode()).hexdigest()[:40]
        secret = hashlib.sha256(("secret" + BOT_TOKEN).encode()).hexdigest()[:40]
        log.info("webhook mode on port %s", PORT)
        app.run_webhook(listen="0.0.0.0", port=PORT, url_path=path, webhook_url=f"{BASE_URL}/{path}",
                        secret_token=secret, allowed_updates=Update.ALL_TYPES, drop_pending_updates=True)
    else:
        log.info("polling mode")
        app.run_polling(allowed_updates=Update.ALL_TYPES, drop_pending_updates=True)


if __name__ == "__main__":
    main()
