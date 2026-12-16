// River Room standalone server. Start with: node river-room-server.mjs
// Deploy as a single Node.js service. PORT is set by the hosting service.
import { createServer } from "node:http";
import { randomBytes, randomInt } from "node:crypto";


const suits = ["♠", "♥", "♦", "♣"];
const suitNames = ["スペード", "ハート", "ダイヤ", "クラブ"];
const ranks = ["", "", "2", "3", "4", "5", "6", "7", "8", "9", "10", "J", "Q", "K", "A"];
const role = ["ハイカード", "ワンペア", "ツーペア", "スリーカード", "ストレート", "フラッシュ", "フルハウス", "フォーカード", "ストレートフラッシュ", "ロイヤルフラッシュ"];
const streets = ["プリフロップ", "フロップ", "ターン", "リバー"];
const cards = Array.from({length:52}, (_, id) => ({id, rank:2 + id % 13, suit:Math.floor(id / 13)}));
const number = value => value.toLocaleString("ja-JP");
function compare(a, b) {
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return Math.sign(a[i] - b[i]);
  }
  return 0;
}
function five(group) {
  const values = group.map(card => card.rank).sort((a, b) => b - a);
  const counts = new Map();
  for (const value of values) counts.set(value, (counts.get(value) || 0) + 1);
  const order = [...counts].sort((a, b) => b[1] - a[1] || b[0] - a[0]);
  const flush = group.every(card => card.suit === group[0].suit);
  const wheel = values.join(",") === "14,5,4,3,2";
  const straight = counts.size === 5 && (values[0] - values[4] === 4 || wheel);
  const top = wheel ? 5 : values[0];
  const [first, second] = order;
  const orderedRanks = order.map(([value]) => value);
  if (straight && flush) return [top === 14 ? 9 : 8, top];
  if (first[1] === 4) return [7, ...orderedRanks];
  if (first[1] === 3 && second[1] === 2) return [6, ...orderedRanks];
  if (flush) return [5, ...values];
  if (straight) return [4, top];
  if (first[1] === 3) return [3, ...orderedRanks];
  if (first[1] === 2) return [second[1] === 2 ? 2 : 1, ...orderedRanks];
  return [0, ...values];
}
function best(group) {
  let score = [-1];
  for (let a = 0; a < group.length - 4; a++)
    for (let b = a + 1; b < group.length - 3; b++)
      for (let c = b + 1; c < group.length - 2; c++)
        for (let d = c + 1; d < group.length - 1; d++)
          for (let e = d + 1; e < group.length; e++) {
            const candidate = five([group[a], group[b], group[c], group[d], group[e]]);
            if (compare(candidate, score) > 0) score = candidate;
          }
  return score;
}


const BB = 20;
const LIVE = p => p.inHand && !p.folded;
const ABLE = p => LIVE(p) && p.stack > 0;
const around = (room, after) => [...room.players.slice(after + 1), ...room.players.slice(0, after + 1)];
const lastIndex = (room, p) => room.players.indexOf(p);
const max = values => Math.max(0, ...values);

function event(room, type, text) {
  room.events.unshift({id: ++room.eventId, type, text});
  room.events.length = Math.min(room.events.length, 18);
}

function commit(p, amount) {
  p.stack -= amount;
  p.bet += amount;
  p.total += amount;
}

function draw(room) {
  room.deck.pop();
  for (let i = room.street === 0 ? 3 : 1; i > 0; i--) room.board.push(room.deck.pop());
  room.street++;
}

function limits(room, player) {
  const others = room.players.filter(p => ABLE(p) && p !== player);
  const ceiling = others.length ? room.price : max(room.players.filter(p => LIVE(p) && p !== player).map(p => p.bet));
  const due = Math.min(player.stack, Math.max(0, ceiling - player.bet));
  const cap = Math.min(player.stack + player.bet, max(others.map(p => p.stack + p.bet)));
  const canRaise = cap > room.price && (player.actedAt === null || room.price - player.actedAt >= room.minRaise);
  return {due, canRaise, min: Math.min(cap, room.price + room.minRaise), max: cap};
}

function finish(room, showdown) {
  room.turn = null;
  room.deadline = 0;
  room.phase = "result";
  const live = room.players.filter(LIVE);
  const scores = new Map(live.map(p => [p, showdown ? best([...p.hole, ...room.board]) : null]));
  const payouts = new Map();
  const totals = [...new Set(room.players.map(p => p.total).filter(Boolean))].sort((a, b) => a - b);
  const order = around(room, room.dealer);
  let previous = 0;
  room.pot = room.players.reduce((total, p) => total + p.total, 0);
  for (const level of totals) {
    const contributors = order.filter(p => p.total >= level);
    const amount = (level - previous) * contributors.length;
    previous = level;
    if (contributors.length === 1) {
      contributors[0].stack += amount;
      continue;
    }
    let eligible = contributors.filter(LIVE);
    if (!eligible.length) eligible = live;
    const highest = showdown ? eligible.map(p => scores.get(p)).sort((a, b) => compare(b, a))[0] : null;
    const winners = showdown ? eligible.filter(p => compare(scores.get(p), highest) === 0) : eligible;
    winners.forEach((p, i) => {
      const share = Math.floor(amount / winners.length) + Number(i < amount % winners.length);
      p.stack += share;
      payouts.set(p, (payouts.get(p) || 0) + share);
    });
  }
  room.result = [...payouts].map(([p, amount]) => ({
    id: p.id, name: p.name, amount, role: showdown ? role[scores.get(p)[0]] : null
  }));
  room.showdown = showdown;
  for (const p of room.players) p.rank = showdown && LIVE(p) ? role[scores.get(p)[0]] : null;
  event(room, "win", room.result.map(p => p.name + " ＋" + p.amount).join(" ／ "));
}

function advance(room, after) {
  const live = room.players.filter(LIVE);
  if (live.length === 1) return finish(room, false);
  const able = live.filter(ABLE);
  const next = around(room, after).find(p => ABLE(p) && (
    able.length <= 1 ? limits(room, p).due > 0 : p.actedAt === null || p.bet < room.price
  ));
  if (next) {
    room.turn = next.id;
    room.move++;
    room.deadline = Date.now() + (next.cpu ? 700 : next.left ? 100 : 45000);
    return;
  }
  if (able.length < 2 || room.street === 3) {
    while (room.street < 3) draw(room);
    return finish(room, true);
  }
  draw(room);
  room.price = 0;
  room.minRaise = BB;
  for (const p of live) {
    p.bet = 0;
    p.actedAt = null;
  }
  event(room, "deal", streets[room.street]);
  advance(room, room.dealer);
}

function startHand(room, seated) {
  if (seated.length < 2) return false;
  const funded = seated.filter(p => p.stack > 0);
  if (funded.length < 2) {
    for (const p of seated) p.stack = 1000;
  }
  const playing = seated.filter(p => p.stack > 0);
  for (const p of room.players) Object.assign(p, {
    inHand: playing.includes(p), folded: false, total: 0, bet: 0, actedAt: null, hole: [], rank: null
  });
  room.phase = "play";
  room.hand++;
  room.street = 0;
  room.board = [];
  room.deck = [...cards];
  for (let i = room.deck.length - 1; i > 0; i--) {
    const j = randomInt(i + 1);
    [room.deck[i], room.deck[j]] = [room.deck[j], room.deck[i]];
  }
  room.events = [];
  room.result = [];
  room.showdown = false;
  const dealer = around(room, room.dealer).find(p => playing.includes(p));
  room.dealer = lastIndex(room, dealer);
  const ordered = around(room, room.dealer).filter(p => playing.includes(p));
  for (let i = 0; i < 2; i++) for (const p of ordered) p.hole.push(room.deck.pop());
  const small = playing.length === 2 ? dealer : ordered[0];
  const big = playing.length === 2 ? ordered[0] : ordered[1];
  const effective = playing.length === 2 ? Math.min(small.stack, big.stack) : BB;
  commit(small, Math.min(10, effective, small.stack));
  commit(big, Math.min(BB, effective, big.stack));
  room.price = Math.min(BB, effective);
  room.minRaise = BB;
  event(room, "deal", "ハンド " + room.hand + " ・ ブラインド 10 / 20");
  advance(room, lastIndex(room, big));
  return true;
}

function act(room, player, action, target) {
  if (room.phase !== "play" || room.turn !== player.id) return false;
  const {due, min, max, canRaise} = limits(room, player);
  let label;
  if (action === "fold") {
    player.folded = true;
    label = "フォールド";
  } else if (action === "call") {
    commit(player, due);
    player.actedAt = room.price;
    label = due ? (player.stack === 0 ? "オールイン " : "コール ") + due : "チェック";
  } else if (action === "raise" && canRaise && Number.isInteger(target) && target >= min && target <= max) {
    label = player.stack === target - player.bet ? "オールイン" : room.price ? "レイズ" : "ベット";
    commit(player, target - player.bet);
    room.minRaise = Math.max(room.minRaise, target - room.price);
    player.actedAt = room.price = target;
    label += " " + target;
  } else return false;
  event(room, action === "call" && !due ? "check" : action, player.name + "　" + label);
  advance(room, lastIndex(room, player));
  return true;
}

function cpuMove(room, p) {
  const {due, min, max: cap, canRaise} = limits(room, p);
  const rank = room.board.length ? best([...p.hole, ...room.board])[0] : 0;
  const [a, b] = p.hole;
  const strong = room.board.length ? rank >= 2 : a.rank === b.rank || Math.min(a.rank, b.rank) >= 11;
  const chance = randomInt(100);
  if (canRaise && (strong ? chance < 35 : chance < 6)) return act(room, p, "raise", Math.min(cap, min + (strong ? 10 : 0)));
  if (!strong && due > 24 && chance < Math.min(75, 25 + due / 5)) return act(room, p, "fold");
  return act(room, p, "call");
}

function view(room, viewer) {
  return {
    me: viewer.id, code: room.code, host: room.host, rev: room.rev,
    move: room.move, phase: room.phase, hand: room.hand, street: room.street, turn: room.turn, deadline: room.deadline,
    pot: room.phase === "result" ? room.pot : room.players.reduce((sum, p) => sum + p.total, 0),
    board: room.board, result: room.result, events: room.events,
    legal: room.turn === viewer.id ? limits(room, viewer) : null,
    players: room.players.map((p, i) => ({
      id: p.id, cpu: p.cpu, name: p.name, avatar: Boolean(p.avatar), avatarRev: p.avatarRev,
      stack: p.stack, bet: p.bet, folded: p.folded, dealer: room.hand > 0 && i === room.dealer,
      inHand: p.inHand, hole: p === viewer || (room.showdown && LIVE(p)) ? p.hole : [],
      rank: p.rank, voice: p.voice, online: p.online
    }))
  };
}


const port = Number(process.env.PORT || 3000);
const rooms = new Map();
const hex = bytes => randomBytes(bytes).toString("hex");
const fail = (status, message) => Object.assign(new Error(message), {status});
const staticTypes = {
  "/": "text/html; charset=utf-8",
  "/practice.html": "text/html; charset=utf-8",
  "/base.css": "text/css; charset=utf-8",
  "/room.css": "text/css; charset=utf-8",
  "/app.mjs": "text/javascript; charset=utf-8",
  "/audio.mjs": "text/javascript; charset=utf-8",
  "/voice.mjs": "text/javascript; charset=utf-8",
  "/poker-core.mjs": "text/javascript; charset=utf-8"
};
const assets = new Map(Object.entries({
  "/": "<!doctype html>\n<html lang=\"ja\">\n<head>\n<meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n<meta name=\"theme-color\" content=\"#101619\">\n<title>River Room | 友達とテキサスホールデム</title>\n<link rel=\"stylesheet\" href=\"/base.css\">\n<link rel=\"stylesheet\" href=\"/room.css\">\n<script type=\"module\" src=\"/app.mjs\"></script>\n</head>\n<body>\n<div class=\"frame\">\n<header>\n  <div class=\"brand\"><span class=\"mark\" aria-hidden=\"true\">♠</span><div><h1>River Room</h1><p>テキサスホールデム</p></div></div>\n  <nav aria-label=\"設定\" class=\"top-actions\">\n    <button class=\"ghost\" id=\"openAudio\">音声設定</button>\n    <button class=\"ghost\" id=\"openProfile\">プロフィール</button>\n  </nav>\n</header>\n<main>\n  <section id=\"home\" class=\"home\">\n    <div class=\"home-copy\">\n      <h2>友達と<br>ポーカーナイト。</h2>\n      <p>2〜6人で遊べるテキサスホールデム。招待リンクを送って、同じテーブルを囲もう。</p>\n      <a class=\"text-link\" href=\"/practice.html\">ひとりでCPUと練習する →</a>\n    </div>\n    <div class=\"panel entry\">\n      <div class=\"entry-profile\"><span class=\"avatar\" id=\"previewAvatar\"></span><div><b id=\"previewName\"></b><button id=\"editProfile\" class=\"text-button\">写真と名前を変更</button></div></div>\n      <form id=\"roomForm\">\n        <button class=\"primary wide\" id=\"createRoom\" type=\"button\">ルームを作る</button>\n        <div class=\"join-row\"><label for=\"code\">招待コード</label><div><input id=\"code\" type=\"text\" maxlength=\"10\" placeholder=\"10桁のコード\" autocomplete=\"off\" autocapitalize=\"characters\" spellcheck=\"false\"><button id=\"joinRoom\" class=\"ghost\">参加</button></div></div>\n      </form>\n      <p id=\"homeError\" class=\"notice\" role=\"status\"></p>\n    </div>\n  </section>\n  <section id=\"room\" hidden aria-label=\"オンラインルーム\">\n    <div class=\"room-bar\">\n      <div><span class=\"hand\">ルーム <span id=\"roomCode\"></span></span><span id=\"network\" class=\"network\" role=\"status\"></span></div>\n      <div class=\"top-actions\"><button class=\"ghost\" id=\"invite\">招待リンク</button><button class=\"ghost\" id=\"leave\">退出</button></div>\n    </div>\n    <div class=\"layout room-layout\">\n      <section class=\"game\" aria-label=\"ポーカーテーブル\">\n        <div class=\"toolbar\"><span id=\"hand\" class=\"hand\"></span><ol class=\"streets\" id=\"streets\" aria-label=\"ラウンド\"></ol><span>ブラインド 10 / 20</span></div>\n        <div class=\"table room-table\">\n          <div id=\"seats\" class=\"room-seats\"></div>\n          <div class=\"resultline\">\n            <div class=\"pot\"><span class=\"chip\" aria-hidden=\"true\"></span>ポット <span id=\"pot\"></span></div>\n            <div class=\"cards\" id=\"board\" aria-label=\"共有カード\"></div>\n            <p class=\"status\" id=\"status\" role=\"status\"></p>\n            <p id=\"deadline\" class=\"deadline\"></p>\n          </div>\n          <div id=\"ownSeat\"></div>\n        </div>\n        <div class=\"controls\">\n          <div class=\"options\" id=\"actions\" hidden><button id=\"fold\">フォールド</button><button class=\"primary\" id=\"call\"></button><button id=\"raise\"></button></div>\n          <div class=\"wager\" id=\"wager\" hidden><label for=\"size\">賭ける合計</label><input id=\"size\" type=\"range\" step=\"1\"><output id=\"amount\" for=\"size\"></output><button class=\"ghost\" id=\"max\">最大</button></div>\n          <div class=\"options\" id=\"start-actions\"><button class=\"primary\" id=\"start\">対戦を始める</button><button id=\"addCpu\">CPU追加</button></div>\n          <p id=\"waitingText\" class=\"waiting\"></p>\n          <p id=\"roomError\" class=\"notice\" role=\"status\"></p>\n        </div>\n      </section>\n      <aside class=\"sidebar\">\n        <section class=\"panel voice-panel\">\n          <h2><span aria-hidden=\"true\">♪</span>ボイスチャット</h2>\n          <p id=\"voiceStatus\" class=\"hint\" role=\"status\">参加するとマイクの許可画面が開きます。</p>\n          <div class=\"voice-actions\"><button class=\"ghost\" id=\"voiceJoin\">通話に参加</button><button class=\"ghost\" id=\"mute\" hidden>ミュート</button></div>\n          <button class=\"ghost\" id=\"unlockVoice\" hidden>通話音声を再生</button>\n          <div id=\"remoteAudio\"></div>\n        </section>\n        <section class=\"panel\">\n          <h2><span aria-hidden=\"true\">≡</span>ハンド履歴</h2>\n          <ol id=\"log\" aria-label=\"最新のアクションから表示\"></ol>\n        </section>\n      </aside>\n    </div>\n  </section>\n</main>\n<p class=\"foot\">ゲーム内チップでプレイ <span aria-hidden=\"true\">·</span> <a href=\"/practice.html\">ルール・練習</a></p>\n</div>\n<dialog id=\"profileDialog\" aria-labelledby=\"profileTitle\">\n  <form id=\"profileForm\">\n    <div class=\"dialoghead\"><h2 id=\"profileTitle\">プロフィール</h2><button type=\"button\" class=\"ghost\" data-close>閉じる</button></div>\n    <label class=\"field\" for=\"name\">ニックネーム<input id=\"name\" maxlength=\"36\" required></label>\n    <div class=\"photo-row\"><span class=\"avatar\" id=\"draftAvatar\"></span><label class=\"field\" for=\"photo\">写真を選ぶ<input id=\"photo\" type=\"file\" accept=\"image/*\"></label></div>\n    <button type=\"button\" class=\"text-button\" id=\"removePhoto\">写真を外す</button>\n    <p class=\"hint\">設定したアイコンは同じルームの参加者に表示されます。</p>\n    <p id=\"profileError\" class=\"notice\" role=\"status\"></p>\n    <button class=\"primary wide\" id=\"saveProfile\">保存</button>\n  </form>\n</dialog>\n<dialog id=\"audioDialog\" aria-labelledby=\"audioTitle\">\n  <div class=\"dialoghead\"><h2 id=\"audioTitle\">音声設定</h2><button class=\"ghost\" data-close>閉じる</button></div>\n  <div class=\"audio-settings\">\n    <label><span>効果音</span><input id=\"sfxOn\" type=\"checkbox\"></label>\n    <label><span>日本語ディーラー</span><input id=\"dealerOn\" type=\"checkbox\"></label>\n    <label><span>BGM</span><input id=\"musicOn\" type=\"checkbox\"></label>\n    <label><span>ゲーム音量</span><input id=\"volume\" type=\"range\" min=\"0\" max=\"100\"></label>\n    <label><span>通話音量</span><input id=\"voiceVolume\" type=\"range\" min=\"0\" max=\"100\"></label>\n  </div>\n  <button class=\"ghost\" id=\"testAudio\">音を試す</button>\n  <p id=\"audioHint\" class=\"hint\" role=\"status\"></p>\n</dialog>\n<dialog id=\"inviteDialog\" aria-labelledby=\"inviteTitle\">\n  <div class=\"dialoghead\"><h2 id=\"inviteTitle\">友達を招待</h2><button class=\"ghost\" data-close>閉じる</button></div>\n  <label class=\"field\" for=\"inviteUrl\">招待リンク<input readonly id=\"inviteUrl\"></label>\n  <button class=\"primary wide\" id=\"copyInvite\">リンクをコピー</button>\n  <p id=\"copyStatus\" class=\"hint\" role=\"status\"></p>\n</dialog>\n</body>\n</html>\n",
  "/practice.html": "<!doctype html>\n<html lang=\"ja\">\n<head>\n<meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n<meta name=\"theme-color\" content=\"#101619\">\n<title>River Room | テキサスホールデム</title>\n<style>\n:root {\n  color-scheme: dark;\n  --bg:#101619; --panel:#171f22; --line:#303a3d;\n  --ink:#f3eee4; --muted:#abb7b5; --gold:#edc984; --dark:#252019;\n}\n* {box-sizing:border-box}\nbody {margin:0; background:radial-gradient(ellipse at 44% 6%,#202a2c 0%,var(--bg) 54%); color:var(--ink); font:14px system-ui,sans-serif; min-height:100vh}\nbutton,input {font:inherit}\nbutton {cursor:pointer}\nbutton:disabled {cursor:default;opacity:.42}\nbutton:focus-visible,input:focus-visible {outline:2px solid var(--gold);outline-offset:3px}\nbutton:hover:not(:disabled) {filter:brightness(1.15)}\n[hidden] {display:none !important}\n.frame {max-width:1180px;margin:auto;padding:0 32px 30px}\nheader {height:88px;display:flex;align-items:center;justify-content:space-between;border-bottom:1px solid var(--line);gap:16px}\n.brand {display:flex;align-items:center;gap:13px}\n.mark {display:grid;place-items:center;width:43px;height:43px;border:1px solid #8c754b;border-radius:12px;color:var(--gold);font-size:28px;background:#242725}\nh1,h2,p {margin:0}\nh1 {font:600 27px/1.04 Georgia,serif;letter-spacing:.015em}\n.brand p {font-size:11px;color:var(--muted);margin-top:5px;letter-spacing:.065em}\n.ghost {background:#20282a;color:var(--ink);border:1px solid #394446;border-radius:9px;padding:9px 13px;font-size:12px;white-space:nowrap}\n.layout {display:grid;grid-template-columns:minmax(0,1fr) 258px;gap:22px;margin-top:24px;align-items:start}\n.game {min-width:0}\n.toolbar {display:flex;justify-content:space-between;align-items:center;gap:8px;margin-bottom:12px;font-size:12px;color:var(--muted)}\n.hand {color:var(--gold);font-weight:700;white-space:nowrap}\n.streets {display:flex;gap:4px;margin:0;padding:0;list-style:none;flex-wrap:wrap;justify-content:center}\n.streets li {padding:5px 8px;border-radius:6px;white-space:nowrap}\n.streets .active {color:var(--ink);background:#33403e}\n.streets .finished {color:#bac3bf}\n.table {\n  position:relative;isolation:isolate;display:grid;justify-items:center;align-content:space-between;\n  gap:17px;min-height:470px;padding:24px 10px;\n  border:7px solid #33312b;border-radius:37% / 30%;\n  background:radial-gradient(ellipse at 50% 47%,#205d4b 0%,#174638 65%,#103329 100%);\n  box-shadow:inset 0 0 0 2px #aa865b80,inset 0 0 42px #051710b0,0 19px 40px #0005,0 0 0 1px #745f48;\n}\n.table::before {\n  content:\"\";position:absolute;z-index:-1;inset:11px;border:1px solid #c2a77242;border-radius:inherit;\n  background:repeating-linear-gradient(117deg,#ffffff04 0 1px,transparent 1px 4px)\n}\n.seat {display:grid;justify-items:center;gap:8px}\n.seatline {display:flex;align-items:center;gap:8px}\n.avatar {width:32px;height:32px;display:grid;place-items:center;border:1px solid #608376;border-radius:50%;background:#112e28;color:var(--gold);font:20px Georgia,serif}\n.seatname {font-weight:750;font-size:13px}\n.stack {color:#dfdcca;font-size:12px;font-variant-numeric:tabular-nums}\n.dealer {display:inline-grid;place-items:center;width:19px;height:19px;border-radius:50%;color:#1c231e;background:#f3e6c8;font-size:10px;font-weight:800}\n.bet {color:#e6d7b4;font-size:11px;min-height:15px}\n.cards {display:flex;justify-content:center;gap:8px}\n.card {\n  width:61px;height:83px;position:relative;display:grid;place-items:center;\n  border-radius:8px;border:1px solid #fff8e8;background:linear-gradient(145deg,#fffaf0,#e9e1d1);\n  color:#1b2827;box-shadow:0 4px 9px #03181272;font-family:Georgia,serif;\n}\n.card b {position:absolute;top:4px;left:6px;font-size:17px;line-height:1}\n.card i {font-style:normal;font-size:35px}\n.card.red {color:#a72e40}\n.card.back {background:repeating-linear-gradient(135deg,#3b4d44 0 2px,#273b33 2px 5px);border:3px solid #d5bb87;color:#edd39b}\n.card.back i {font-size:23px}\n.card.empty {background:#0e302568;color:#c9dbcb55;border:1px dashed #a1c6a184;box-shadow:none}\n.card.empty i {font-size:19px}\n.resultline {width:min(100%,440px);display:grid;justify-items:center;gap:11px}\n.pot {display:flex;gap:8px;align-items:center;border:1px solid #b4a27566;background:#0f3029;border-radius:999px;padding:5px 12px;color:var(--gold);font-weight:750;font-variant-numeric:tabular-nums}\n.chip {display:inline-block;width:17px;height:17px;border:2px dashed currentColor;border-radius:50%;box-shadow:inset 0 0 0 2px #25221f}\n.status {text-align:center;min-height:20px;color:#fff5de;font-size:13px;font-weight:650;line-height:1.45}\n.controls {margin-top:16px;padding:13px 15px;border-radius:14px;background:var(--panel);border:1px solid var(--line)}\n.options,.wager {display:flex;align-items:center;gap:9px}\n.options button {flex:1;min-height:43px;border-radius:8px;border:1px solid #455250;color:var(--ink);background:#222c2d;font-weight:750;padding:7px 5px}\n.options .primary {border-color:#f0ce91;background:#e7bf75;color:var(--dark)}\n.wager {padding:11px 1px 0;color:var(--muted);font-size:12px;flex-wrap:wrap}\n.wager input {accent-color:var(--gold);flex:1;min-width:75px}\n.wager output {min-width:42px;text-align:right;color:var(--gold);font-weight:700;font-variant-numeric:tabular-nums}\n.wager button {padding:3px 7px}\n.sidebar {display:grid;gap:14px}\n.panel {background:var(--panel);border:1px solid var(--line);border-radius:14px;padding:16px}\n.panel h2 {font-size:13px;margin-bottom:12px;display:flex;align-items:center;gap:8px}\n.panel h2 span {color:var(--gold);font-size:16px}\n.score {display:grid;grid-template-columns:repeat(3,1fr);text-align:center;gap:7px}\n.score div {background:#20292b;border-radius:8px;padding:10px 3px}\n.score b {display:block;font:600 23px Georgia,serif;color:var(--gold);font-variant-numeric:tabular-nums}\n.score small {color:var(--muted);font-size:11px}\n#log {margin:0;padding:0;list-style:none;max-height:240px;overflow:auto;scrollbar-width:thin}\n#log li {border-top:1px solid #2c3638;padding:8px 0;color:var(--muted);font-size:12px;line-height:1.4}\n#log li:first-child {color:var(--ink)}\n.foot {color:var(--muted);font-size:11px;text-align:center;margin-top:15px}\ndialog {border:1px solid #52625f;border-radius:14px;background:var(--panel);color:var(--ink);width:min(450px,calc(100% - 28px));padding:22px}\ndialog::backdrop {background:#090d0bd0}\n.dialoghead {display:flex;align-items:center;justify-content:space-between;gap:14px;margin-bottom:12px}\n.dialoghead h2 {font-size:18px}\ndialog p {line-height:1.75;margin-bottom:8px;color:#d1d9d4}\ndialog ol {padding-left:26px;columns:2;line-height:1.75;color:var(--gold)}\n@media(max-width:820px) {\n  .layout {grid-template-columns:minmax(0,1fr)}\n  .sidebar {grid-template-columns:1fr 1fr}\n}\n@media(max-width:520px) {\n  .frame {padding:0 12px 22px}\n  header {height:65px}\n  .mark {width:36px;height:36px;font-size:23px}\n  h1 {font-size:23px}\n  .layout {margin-top:14px;gap:14px}\n  .toolbar {font-size:10px;margin-bottom:9px}\n  .streets {gap:0}\n  .streets li {padding:5px 4px}\n  .table {min-height:395px;border-width:5px;border-radius:29% / 20%;gap:12px;padding:17px 8px}\n  .table::before {inset:6px}\n  .cards {gap:5px}\n  .card {width:clamp(43px,12vw,56px);height:64px;border-radius:6px}\n  .card i {font-size:28px}\n  .card b {font-size:14px}\n  .resultline {gap:7px}\n  .status {font-size:12px}\n  .controls {margin-top:12px;padding:10px}\n  .panel {padding:12px}\n  .sidebar {gap:9px}\n}\n</style>\n</head>\n<body>\n<div class=\"frame\">\n  <header>\n    <div class=\"brand\"><div class=\"mark\" aria-hidden=\"true\">♠</div><div><h1>River Room</h1><p>テキサスホールデム</p></div></div>\n    <div style=\"display:flex;gap:8px;align-items:center\"><a class=\"ghost\" href=\"./\" style=\"text-decoration:none\">ルームへ</a><button class=\"ghost\" id=\"help\">遊び方・役一覧</button></div>\n  </header>\n  <main class=\"layout\">\n    <section class=\"game\" aria-label=\"ポーカーテーブル\">\n      <div class=\"toolbar\">\n        <span id=\"hand\" class=\"hand\"></span>\n        <ol class=\"streets\" id=\"streets\" aria-label=\"ラウンド\"></ol>\n        <span>ブラインド 10 / 20</span>\n      </div>\n      <div class=\"table\">\n        <div class=\"seat\">\n          <div class=\"seatline\"><span class=\"avatar\" aria-hidden=\"true\">♣</span><div><div class=\"seatname\">CPU <span class=\"dealer\" id=\"cpuDealer\" aria-label=\"ディーラー\">D</span></div><p class=\"stack\" id=\"cpuStack\"></p></div></div>\n          <div class=\"cards\" id=\"cpuCards\" aria-label=\"CPUの手札\"></div>\n          <div class=\"bet\" id=\"cpuBet\"></div>\n        </div>\n        <div class=\"resultline\">\n          <div class=\"pot\"><span class=\"chip\" aria-hidden=\"true\"></span>ポット <span id=\"pot\"></span></div>\n          <div class=\"cards\" id=\"board\" aria-label=\"共有カード\"></div>\n          <p class=\"status\" id=\"status\" role=\"status\"></p>\n        </div>\n        <div class=\"seat\">\n          <div class=\"bet\" id=\"playerBet\"></div>\n          <div class=\"cards\" id=\"playerCards\" aria-label=\"あなたの手札\"></div>\n          <div class=\"seatline\"><span class=\"avatar\" aria-hidden=\"true\">♠</span><div><div class=\"seatname\">あなた <span class=\"dealer\" id=\"playerDealer\" aria-label=\"ディーラー\">D</span></div><p class=\"stack\" id=\"playerStack\"></p></div></div>\n        </div>\n      </div>\n      <div class=\"controls\">\n        <div class=\"options\" id=\"actions\">\n          <button id=\"fold\">フォールド</button><button id=\"call\" class=\"primary\"></button><button id=\"raise\"></button>\n        </div>\n        <div class=\"wager\" id=\"wager\"><label for=\"size\">賭ける合計</label><input id=\"size\" type=\"range\" step=\"1\"><output id=\"amount\" for=\"size\"></output><button class=\"ghost\" id=\"maximum\">最大</button></div>\n        <div class=\"options\" id=\"nextRow\" hidden><button class=\"primary\" id=\"next\"></button></div>\n      </div>\n    </section>\n    <aside class=\"sidebar\" aria-label=\"対戦情報\">\n      <section class=\"panel\">\n        <h2><span aria-hidden=\"true\">♢</span>戦績</h2>\n        <div class=\"score\"><div><b id=\"wins\">0</b><small>勝ち</small></div><div><b id=\"losses\">0</b><small>負け</small></div><div><b id=\"ties\">0</b><small>引き分け</small></div></div>\n      </section>\n      <section class=\"panel\">\n        <h2><span aria-hidden=\"true\">≡</span>ハンド履歴</h2>\n        <ol id=\"log\" aria-label=\"最新のアクションから表示\"></ol>\n      </section>\n    </aside>\n  </main>\n  <p class=\"foot\">ゲーム内チップでプレイ</p>\n</div>\n<dialog id=\"rules\" aria-labelledby=\"ruleTitle\">\n  <div class=\"dialoghead\"><h2 id=\"ruleTitle\">遊び方・役一覧</h2><button class=\"ghost\" id=\"close\">閉じる</button></div>\n  <p>手札2枚と共有カード5枚から、最も強い5枚の組み合わせを作ります。相手がフォールドするか、最後に強い役を持っていればポットを獲得します。</p>\n  <p>チェックで賭けずに進み、コールで相手の額に合わせます。ベット・レイズで賭け金を上げ、フォールドでそのハンドを降ります。</p>\n  <p>役の強さ（上から順）</p>\n  <ol><li>ロイヤルフラッシュ</li><li>ストレートフラッシュ</li><li>フォーカード</li><li>フルハウス</li><li>フラッシュ</li><li>ストレート</li><li>スリーカード</li><li>ツーペア</li><li>ワンペア</li><li>ハイカード</li></ol>\n</dialog>\n<script>\n\"use strict\";\nconst $ = id => document.getElementById(id);\nconst suits = [\"♠\", \"♥\", \"♦\", \"♣\"];\nconst suitNames = [\"スペード\", \"ハート\", \"ダイヤ\", \"クラブ\"];\nconst ranks = [\"\", \"\", \"2\", \"3\", \"4\", \"5\", \"6\", \"7\", \"8\", \"9\", \"10\", \"J\", \"Q\", \"K\", \"A\"];\nconst role = [\"ハイカード\", \"ワンペア\", \"ツーペア\", \"スリーカード\", \"ストレート\", \"フラッシュ\", \"フルハウス\", \"フォーカード\", \"ストレートフラッシュ\", \"ロイヤルフラッシュ\"];\nconst streets = [\"プリフロップ\", \"フロップ\", \"ターン\", \"リバー\"];\nconst cards = Array.from({length:52}, (_, id) => ({id, rank:2 + id % 13, suit:Math.floor(id / 13)}));\nconst number = value => value.toLocaleString(\"ja-JP\");\nconst bigBlind = 20;\nlet stack, stats, hand, dealer, deck, hole, board, bets, pot, street, turn, waiting, raiseSize, done, reveal, message, history, timer;\n\nfunction compare(a, b) {\n  for (let i = 0; i < a.length; i++) {\n    if (a[i] !== b[i]) return Math.sign(a[i] - b[i]);\n  }\n  return 0;\n}\nfunction five(group) {\n  const values = group.map(card => card.rank).sort((a, b) => b - a);\n  const counts = new Map();\n  for (const value of values) counts.set(value, (counts.get(value) || 0) + 1);\n  const order = [...counts].sort((a, b) => b[1] - a[1] || b[0] - a[0]);\n  const flush = group.every(card => card.suit === group[0].suit);\n  const wheel = values.join(\",\") === \"14,5,4,3,2\";\n  const straight = counts.size === 5 && (values[0] - values[4] === 4 || wheel);\n  const top = wheel ? 5 : values[0];\n  const [first, second] = order;\n  const orderedRanks = order.map(([value]) => value);\n  if (straight && flush) return [top === 14 ? 9 : 8, top];\n  if (first[1] === 4) return [7, ...orderedRanks];\n  if (first[1] === 3 && second[1] === 2) return [6, ...orderedRanks];\n  if (flush) return [5, ...values];\n  if (straight) return [4, top];\n  if (first[1] === 3) return [3, ...orderedRanks];\n  if (first[1] === 2) return [second[1] === 2 ? 2 : 1, ...orderedRanks];\n  return [0, ...values];\n}\nfunction best(group) {\n  let score = [-1];\n  for (let a = 0; a < group.length - 4; a++)\n    for (let b = a + 1; b < group.length - 3; b++)\n      for (let c = b + 1; c < group.length - 2; c++)\n        for (let d = c + 1; d < group.length - 1; d++)\n          for (let e = d + 1; e < group.length; e++) {\n            const candidate = five([group[a], group[b], group[c], group[d], group[e]]);\n            if (compare(candidate, score) > 0) score = candidate;\n          }\n  return score;\n}\nfunction shuffled(source) {\n  const result = [...source];\n  for (let i = result.length - 1; i > 0; i--) {\n    const j = Math.floor(Math.random() * (i + 1));\n    [result[i], result[j]] = [result[j], result[i]];\n  }\n  return result;\n}\nfunction log(text) {\n  history.unshift(text);\n  if (history.length > 15) history.pop();\n}\nfunction commit(player, value) {\n  stack[player] -= value;\n  bets[player] += value;\n  pot += value;\n}\nfunction startMatch() {\n  stack = [1000, 1000];\n  stats = [0, 0, 0];\n  hand = 0;\n  dealer = 1;\n  deal();\n}\nfunction deal() {\n  clearTimeout(timer);\n  hand++;\n  dealer = 1 - dealer;\n  deck = shuffled(cards);\n  hole = [[], []];\n  for (let i = 0; i < 2; i++) {\n    hole[dealer].push(deck.pop());\n    hole[1 - dealer].push(deck.pop());\n  }\n  board = [];\n  bets = [0, 0];\n  pot = 0;\n  street = 0;\n  done = reveal = false;\n  history = [];\n  waiting = new Set([0, 1]);\n  raiseSize = bigBlind;\n  const effective = Math.min(...stack);\n  commit(dealer, Math.min(bigBlind / 2, effective));\n  commit(1 - dealer, Math.min(bigBlind, effective));\n  log(\"ブラインド \" + bets[dealer] + \" / \" + bets[1 - dealer]);\n  if (bets[0] === bets[1] && stack.includes(0)) endRound();\n  else setTurn(dealer);\n}\nfunction setTurn(player) {\n  turn = player;\n  message = player === 0 ? \"あなたの番です\" : \"CPUが考えています…\";\n  render(true);\n  if (player === 1) timer = setTimeout(cpuAction, 620);\n}\nfunction limits(player) {\n  const ceiling = Math.max(...bets);\n  return {\n    due: ceiling - bets[player],\n    min: ceiling + raiseSize,\n    max: Math.min(bets[player] + stack[player], bets[1 - player] + stack[1 - player]),\n    canRaise: Math.min(bets[player] + stack[player], bets[1 - player] + stack[1 - player]) > ceiling\n  };\n}\nfunction act(player, action, target) {\n  if (done || player !== turn) return;\n  const name = player === 0 ? \"あなた\" : \"CPU\";\n  const other = 1 - player;\n  const {due, min, max, canRaise} = limits(player);\n  if (action === \"fold\") {\n    log(name + \"がフォールド\");\n    finish(other, name + \"がフォールド\");\n    return;\n  }\n  if (action === \"raise\") {\n    if (!canRaise || !Number.isInteger(target) || target < Math.min(min, max) || target > max) return;\n    const ceiling = Math.max(...bets);\n    const label = ceiling ? \"がレイズ\" : \"がベット\";\n    raiseSize = Math.max(raiseSize, target - ceiling);\n    commit(player, target - bets[player]);\n    waiting = new Set([other]);\n    log(name + label + \" \" + number(target));\n  } else {\n    commit(player, due);\n    waiting.delete(player);\n    log(name + (due ? \"がコール \" + number(due) : \"がチェック\"));\n  }\n  if (bets[0] === bets[1] && (waiting.size === 0 || stack.includes(0))) endRound();\n  else setTurn(other);\n}\nfunction draw(count) {\n  deck.pop();\n  for (let i = 0; i < count; i++) board.push(deck.pop());\n}\nfunction endRound() {\n  if (street === 3 || stack.includes(0)) {\n    while (street < 3) {\n      draw(street === 0 ? 3 : 1);\n      street++;\n    }\n    reveal = true;\n    const scores = hole.map(group => best([...group, ...board]));\n    const result = compare(scores[0], scores[1]);\n    finish(result === 0 ? null : result > 0 ? 0 : 1,\n      \"あなた \" + role[scores[0][0]] + \" ・ CPU \" + role[scores[1][0]]);\n    return;\n  }\n  draw(street === 0 ? 3 : 1);\n  street++;\n  bets = [0, 0];\n  waiting = new Set([0, 1]);\n  raiseSize = bigBlind;\n  log(streets[street]);\n  setTurn(1 - dealer);\n}\nfunction finish(winner, detail) {\n  done = true;\n  let headline;\n  if (winner === null) {\n    stack[0] += pot / 2;\n    stack[1] += pot / 2;\n    stats[2]++;\n    headline = \"引き分け\";\n  } else {\n    stack[winner] += pot;\n    stats[winner]++;\n    headline = winner === 0 ? \"あなたの勝ち\" : \"CPUの勝ち\";\n    headline += \" ＋\" + number(pot);\n  }\n  message = headline + \" ｜ \" + detail;\n  log(headline);\n  render(false);\n}\nfunction cpuAction() {\n  const known = new Set([...hole[1], ...board].map(card => card.id));\n  const unknown = cards.filter(card => !known.has(card.id));\n  let points = 0;\n  const samples = 42;\n  for (let i = 0; i < samples; i++) {\n    const sample = shuffled(unknown);\n    const fullBoard = board.concat(sample.slice(2, 2 + 5 - board.length));\n    const result = compare(best([...hole[1], ...fullBoard]), best([...sample.slice(0, 2), ...fullBoard]));\n    points += (result + 1) / 2;\n  }\n  const equity = points / samples;\n  const {due, min, max, canRaise} = limits(1);\n  const chance = Math.random();\n  if (due && equity + 0.05 < due / (pot + due) && chance < 0.88) act(1, \"fold\");\n  else if (canRaise && ((equity > 0.62 && chance < 0.58) || (!due && chance < 0.075))) {\n    const target = Math.max(...bets) + Math.max(raiseSize, Math.round(pot * 0.48));\n    act(1, \"raise\", Math.min(max, Math.max(min, target)));\n  } else act(1, \"call\");\n}\nfunction showCards(id, group, size, covered = false) {\n  $(id).replaceChildren(...Array.from({length:size}, (_, i) => {\n    const tile = document.createElement(\"span\");\n    const card = group[i];\n    tile.className = \"card\";\n    tile.setAttribute(\"role\", \"img\");\n    const suit = document.createElement(\"i\");\n    suit.setAttribute(\"aria-hidden\", \"true\");\n    if (!card || covered) {\n      tile.classList.add(covered ? \"back\" : \"empty\");\n      tile.setAttribute(\"aria-label\", covered ? \"伏せ札\" : \"未公開\");\n      suit.textContent = covered ? \"♠\" : \"◇\";\n    } else {\n      if (card.suit === 1 || card.suit === 2) tile.classList.add(\"red\");\n      const rank = document.createElement(\"b\");\n      rank.textContent = ranks[card.rank];\n      rank.setAttribute(\"aria-hidden\", \"true\");\n      tile.setAttribute(\"aria-label\", suitNames[card.suit] + \"の\" + ranks[card.rank]);\n      suit.textContent = suits[card.suit];\n      tile.append(rank);\n    }\n    tile.append(suit);\n    return tile;\n  }));\n}\nfunction render(resetSize) {\n  $(\"hand\").textContent = \"ハンド \" + hand;\n  $(\"streets\").replaceChildren(...streets.map((label, i) => {\n    const item = document.createElement(\"li\");\n    item.textContent = label;\n    item.className = i === street ? \"active\" : i < street ? \"finished\" : \"\";\n    if (i === street) item.setAttribute(\"aria-current\", \"step\");\n    return item;\n  }));\n  $(\"pot\").textContent = number(pot);\n  $(\"status\").textContent = message;\n  [\"player\", \"cpu\"].forEach((prefix, i) => {\n    $(prefix + \"Dealer\").hidden = dealer !== i;\n    $(prefix + \"Stack\").textContent = number(stack[i]) + \" チップ\";\n    $(prefix + \"Bet\").textContent = !done && bets[i] ? \"賭け金 \" + number(bets[i]) : \"\";\n    showCards(prefix + \"Cards\", hole[i], 2, i === 1 && !reveal);\n  });\n  showCards(\"board\", board, 5);\n  [\"wins\", \"losses\", \"ties\"].forEach((id, i) => { $(id).textContent = stats[i]; });\n  $(\"log\").replaceChildren(...history.map(entry => {\n    const li = document.createElement(\"li\");\n    li.textContent = entry;\n    return li;\n  }));\n  $(\"actions\").hidden = $(\"wager\").hidden = done;\n  $(\"nextRow\").hidden = !done;\n  $(\"next\").textContent = stack.includes(0) ? \"新しい対戦を始める\" : \"次のハンド\";\n  if (done) return;\n  const {due, min, max, canRaise} = limits(0);\n  $(\"fold\").disabled = $(\"call\").disabled = turn !== 0;\n  $(\"raise\").disabled = $(\"size\").disabled = $(\"maximum\").disabled = turn !== 0 || !canRaise;\n  $(\"wager\").hidden = !canRaise;\n  $(\"call\").textContent = due ? \"コール \" + number(due) : \"チェック\";\n  $(\"size\").min = Math.min(min, max);\n  $(\"size\").max = max;\n  if (resetSize) $(\"size\").value = Math.min(min, max);\n  renderSize();\n}\nfunction renderSize() {\n  const size = Number($(\"size\").value);\n  $(\"amount\").value = number(size);\n  const ceiling = Math.max(...bets);\n  const label = size === bets[0] + stack[0] && size > ceiling ? \"オールイン\" : ceiling ? \"レイズ\" : \"ベット\";\n  $(\"raise\").textContent = limits(0).canRaise ? label + \" \" + number(size) : label;\n}\n$(\"fold\").onclick = () => act(0, \"fold\");\n$(\"call\").onclick = () => act(0, \"call\");\n$(\"raise\").onclick = () => act(0, \"raise\", Number($(\"size\").value));\n$(\"size\").oninput = renderSize;\n$(\"maximum\").onclick = () => { $(\"size\").value = $(\"size\").max; renderSize(); };\n$(\"next\").onclick = () => { if (stack.includes(0)) startMatch(); else deal(); };\n$(\"help\").onclick = () => $(\"rules\").showModal();\n$(\"close\").onclick = () => $(\"rules\").close();\nstartMatch();\n</script>\n</body>\n</html>\n",
  "/base.css": ":root {\n  color-scheme: dark;\n  --bg:#101619; --panel:#171f22; --line:#303a3d;\n  --ink:#f3eee4; --muted:#abb7b5; --gold:#edc984; --dark:#252019;\n}\n* {box-sizing:border-box}\nbody {margin:0; background:radial-gradient(ellipse at 44% 6%,#202a2c 0%,var(--bg) 54%); color:var(--ink); font:14px system-ui,sans-serif; min-height:100vh}\nbutton,input {font:inherit}\nbutton {cursor:pointer}\nbutton:disabled {cursor:default;opacity:.42}\nbutton:focus-visible,input:focus-visible {outline:2px solid var(--gold);outline-offset:3px}\nbutton:hover:not(:disabled) {filter:brightness(1.15)}\n[hidden] {display:none !important}\n.frame {max-width:1180px;margin:auto;padding:0 32px 30px}\nheader {height:88px;display:flex;align-items:center;justify-content:space-between;border-bottom:1px solid var(--line);gap:16px}\n.brand {display:flex;align-items:center;gap:13px}\n.mark {display:grid;place-items:center;width:43px;height:43px;border:1px solid #8c754b;border-radius:12px;color:var(--gold);font-size:28px;background:#242725}\nh1,h2,p {margin:0}\nh1 {font:600 27px/1.04 Georgia,serif;letter-spacing:.015em}\n.brand p {font-size:11px;color:var(--muted);margin-top:5px;letter-spacing:.065em}\n.ghost {background:#20282a;color:var(--ink);border:1px solid #394446;border-radius:9px;padding:9px 13px;font-size:12px;white-space:nowrap}\n.layout {display:grid;grid-template-columns:minmax(0,1fr) 258px;gap:22px;margin-top:24px;align-items:start}\n.game {min-width:0}\n.toolbar {display:flex;justify-content:space-between;align-items:center;gap:8px;margin-bottom:12px;font-size:12px;color:var(--muted)}\n.hand {color:var(--gold);font-weight:700;white-space:nowrap}\n.streets {display:flex;gap:4px;margin:0;padding:0;list-style:none;flex-wrap:wrap;justify-content:center}\n.streets li {padding:5px 8px;border-radius:6px;white-space:nowrap}\n.streets .active {color:var(--ink);background:#33403e}\n.streets .finished {color:#bac3bf}\n.table {\n  position:relative;isolation:isolate;display:grid;justify-items:center;align-content:space-between;\n  gap:17px;min-height:470px;padding:24px 10px;\n  border:7px solid #33312b;border-radius:37% / 30%;\n  background:radial-gradient(ellipse at 50% 47%,#205d4b 0%,#174638 65%,#103329 100%);\n  box-shadow:inset 0 0 0 2px #aa865b80,inset 0 0 42px #051710b0,0 19px 40px #0005,0 0 0 1px #745f48;\n}\n.table::before {\n  content:\"\";position:absolute;z-index:-1;inset:11px;border:1px solid #c2a77242;border-radius:inherit;\n  background:repeating-linear-gradient(117deg,#ffffff04 0 1px,transparent 1px 4px)\n}\n.seat {display:grid;justify-items:center;gap:8px}\n.seatline {display:flex;align-items:center;gap:8px}\n.avatar {width:32px;height:32px;display:grid;place-items:center;border:1px solid #608376;border-radius:50%;background:#112e28;color:var(--gold);font:20px Georgia,serif}\n.seatname {font-weight:750;font-size:13px}\n.stack {color:#dfdcca;font-size:12px;font-variant-numeric:tabular-nums}\n.dealer {display:inline-grid;place-items:center;width:19px;height:19px;border-radius:50%;color:#1c231e;background:#f3e6c8;font-size:10px;font-weight:800}\n.bet {color:#e6d7b4;font-size:11px;min-height:15px}\n.cards {display:flex;justify-content:center;gap:8px}\n.card {\n  width:61px;height:83px;position:relative;display:grid;place-items:center;\n  border-radius:8px;border:1px solid #fff8e8;background:linear-gradient(145deg,#fffaf0,#e9e1d1);\n  color:#1b2827;box-shadow:0 4px 9px #03181272;font-family:Georgia,serif;\n}\n.card b {position:absolute;top:4px;left:6px;font-size:17px;line-height:1}\n.card i {font-style:normal;font-size:35px}\n.card.red {color:#a72e40}\n.card.back {background:repeating-linear-gradient(135deg,#3b4d44 0 2px,#273b33 2px 5px);border:3px solid #d5bb87;color:#edd39b}\n.card.back i {font-size:23px}\n.card.empty {background:#0e302568;color:#c9dbcb55;border:1px dashed #a1c6a184;box-shadow:none}\n.card.empty i {font-size:19px}\n.resultline {width:min(100%,440px);display:grid;justify-items:center;gap:11px}\n.pot {display:flex;gap:8px;align-items:center;border:1px solid #b4a27566;background:#0f3029;border-radius:999px;padding:5px 12px;color:var(--gold);font-weight:750;font-variant-numeric:tabular-nums}\n.chip {display:inline-block;width:17px;height:17px;border:2px dashed currentColor;border-radius:50%;box-shadow:inset 0 0 0 2px #25221f}\n.status {text-align:center;min-height:20px;color:#fff5de;font-size:13px;font-weight:650;line-height:1.45}\n.controls {margin-top:16px;padding:13px 15px;border-radius:14px;background:var(--panel);border:1px solid var(--line)}\n.options,.wager {display:flex;align-items:center;gap:9px}\n.options button {flex:1;min-height:43px;border-radius:8px;border:1px solid #455250;color:var(--ink);background:#222c2d;font-weight:750;padding:7px 5px}\n.options .primary {border-color:#f0ce91;background:#e7bf75;color:var(--dark)}\n.wager {padding:11px 1px 0;color:var(--muted);font-size:12px;flex-wrap:wrap}\n.wager input {accent-color:var(--gold);flex:1;min-width:75px}\n.wager output {min-width:42px;text-align:right;color:var(--gold);font-weight:700;font-variant-numeric:tabular-nums}\n.wager button {padding:3px 7px}\n.sidebar {display:grid;gap:14px}\n.panel {background:var(--panel);border:1px solid var(--line);border-radius:14px;padding:16px}\n.panel h2 {font-size:13px;margin-bottom:12px;display:flex;align-items:center;gap:8px}\n.panel h2 span {color:var(--gold);font-size:16px}\n.score {display:grid;grid-template-columns:repeat(3,1fr);text-align:center;gap:7px}\n.score div {background:#20292b;border-radius:8px;padding:10px 3px}\n.score b {display:block;font:600 23px Georgia,serif;color:var(--gold);font-variant-numeric:tabular-nums}\n.score small {color:var(--muted);font-size:11px}\n#log {margin:0;padding:0;list-style:none;max-height:240px;overflow:auto;scrollbar-width:thin}\n#log li {border-top:1px solid #2c3638;padding:8px 0;color:var(--muted);font-size:12px;line-height:1.4}\n#log li:first-child {color:var(--ink)}\n.foot {color:var(--muted);font-size:11px;text-align:center;margin-top:15px}\ndialog {border:1px solid #52625f;border-radius:14px;background:var(--panel);color:var(--ink);width:min(450px,calc(100% - 28px));padding:22px}\ndialog::backdrop {background:#090d0bd0}\n.dialoghead {display:flex;align-items:center;justify-content:space-between;gap:14px;margin-bottom:12px}\n.dialoghead h2 {font-size:18px}\ndialog p {line-height:1.75;margin-bottom:8px;color:#d1d9d4}\ndialog ol {padding-left:26px;columns:2;line-height:1.75;color:var(--gold)}\n@media(max-width:820px) {\n  .layout {grid-template-columns:minmax(0,1fr)}\n  .sidebar {grid-template-columns:1fr 1fr}\n}\n@media(max-width:520px) {\n  .frame {padding:0 12px 22px}\n  header {height:65px}\n  .mark {width:36px;height:36px;font-size:23px}\n  h1 {font-size:23px}\n  .layout {margin-top:14px;gap:14px}\n  .toolbar {font-size:10px;margin-bottom:9px}\n  .streets {gap:0}\n  .streets li {padding:5px 4px}\n  .table {min-height:395px;border-width:5px;border-radius:29% / 20%;gap:12px;padding:17px 8px}\n  .table::before {inset:6px}\n  .cards {gap:5px}\n  .card {width:clamp(43px,12vw,56px);height:64px;border-radius:6px}\n  .card i {font-size:28px}\n  .card b {font-size:14px}\n  .resultline {gap:7px}\n  .status {font-size:12px}\n  .controls {margin-top:12px;padding:10px}\n  .panel {padding:12px}\n  .sidebar {gap:9px}\n}\n",
  "/room.css": "main {min-height:60vh}\n.top-actions, .room-bar, .voice-actions {display:flex;align-items:center;gap:8px}\n.home {\n  display:grid;grid-template-columns:minmax(0,1fr) minmax(270px,390px);gap:36px;align-items:center;\n  margin:38px auto 22px;padding:clamp(24px,5vw,78px);\n  position:relative;isolation:isolate;background:radial-gradient(ellipse at 26% 52%,#235746,#142c26 63%,#101c1b);\n  border:1px solid #67705b;border-radius:32px;overflow:hidden;\n}\n.home::before {\n  content:\"\";position:absolute;inset:12px;z-index:-1;border:1px solid #baa16b41;border-radius:22px;pointer-events:none;\n  background:repeating-linear-gradient(117deg,#ffffff05 0 1px,transparent 1px 4px);\n}\n.home-copy h2 {font:650 clamp(31px,5.5vw,65px)/1.13 Georgia,serif;letter-spacing:.025em}\n.home-copy p {color:#d3ded3;line-height:1.75;margin:16px 0}\n.text-link, .text-button, .foot a {color:var(--gold)}\n.text-button {border:0;background:none;text-align:left;padding:0;display:block;font-size:12px}\n.text-link {text-underline-offset:4px}\n.entry {padding:20px}\n.entry-profile {display:flex;gap:10px;align-items:center;margin-bottom:14px}\n.entry-profile .avatar, .photo-row .avatar {width:46px;height:46px;flex:none}\n.avatar img {display:block;width:100%;height:100%;border-radius:50%;object-fit:cover}\n.wide {width:100%;min-height:42px;border-radius:8px;padding:8px 12px;font-weight:750}\n.primary {border:1px solid #f0ce91;background:#e7bf75;color:var(--dark)}\n.join-row {margin-top:14px}\n.join-row label,.field {display:grid;gap:6px;color:var(--muted);font-size:12px}\n.join-row > div {display:flex;gap:8px;margin-top:6px}\ninput[type=text], input:not([type]) {background:#10191b;border:1px solid #485755;border-radius:8px;padding:9px 10px;color:var(--ink);min-width:0;width:100%}\n.room-bar {justify-content:space-between;margin-top:18px;gap:10px;flex-wrap:wrap}\n.room-layout {margin-top:12px}\n.network,.deadline,.hint,.waiting {color:var(--muted);font-size:12px;line-height:1.55}\n.network {margin-left:8px}\n.deadline {color:#dbc69a;min-height:16px;text-align:center}\n.room-table {align-content:center;min-height:460px;gap:15px;border-radius:28% / 19%}\n.room-seats {display:flex;flex-wrap:wrap;justify-content:center;gap:9px;width:100%;max-width:625px}\n.room-seat {display:grid;justify-items:center;gap:5px;min-width:105px;padding:6px 5px;border:1px solid transparent;border-radius:11px}\n.room-seat.current {border-color:#d9ad67;background:#133c2fa0}\n.room-seat.folded .cards {opacity:.48}\n.room-seat .seatline {gap:5px}\n.room-seat .avatar {width:29px;height:29px;flex:none}\n.room-seat .seatname {max-width:110px;overflow-wrap:anywhere}\n.room-seat .bet {text-align:center}\n.room-seats .card {width:32px;height:43px;border-radius:5px}\n.room-seats .card i {font-size:19px}\n.room-seats .card b {font-size:11px;left:3px;top:2px}\n.room-seat .remove {font-size:10px;padding:1px 5px}\n.room-seat .online-voice {color:var(--gold);font-size:10px}\n.waiting:not(:empty) {margin-top:6px;text-align:center}\n.notice {color:#f5b6ab;font-size:12px;line-height:1.55}\n.notice:not(:empty) {margin-top:8px}\n.voice-actions {flex-wrap:wrap;margin-top:10px}\n#unlockVoice {margin-top:8px}\n.audio-settings {display:grid;gap:12px;margin:16px 0}\n.audio-settings label {display:flex;align-items:center;justify-content:space-between;gap:10px}\n.audio-settings input, #size {accent-color:var(--gold)}\n#remoteAudio {display:none}\n.photo-row {display:flex;align-items:center;gap:9px;margin:12px 0}\n.photo-row .field {min-width:0}\n.photo-row input {max-width:100%}\ndialog .wide {margin-top:12px}\ndialog .hint {margin-top:9px}\n@media(max-width:650px) {\n  .home {grid-template-columns:1fr;margin-top:16px;gap:18px}\n  .home-copy p {margin:8px 0}\n  .room-table {min-height:390px}\n  .room-seats {gap:3px}\n  .room-seat {min-width:77px;padding:4px 2px}\n  .room-seat .seatname {max-width:68px;font-size:11px}\n  .room-seat .avatar {width:22px;height:22px;font-size:13px}\n  .room-seat .stack {font-size:10px}\n}\n@media(max-width:380px) {\n  .top-actions .ghost {padding-inline:7px;font-size:11px}\n  .room-layout .sidebar {grid-template-columns:1fr}\n}\n",
  "/app.mjs": "import {suits, suitNames, ranks, streets, number} from \"./poker-core.mjs\";\nimport {audioSettings, applyAudio, playCue, speak, unlockAudio} from \"./audio.mjs\";\nimport {RoomVoice} from \"./voice.mjs\";\n\nconst $ = id => document.getElementById(id);\nconst el = (tag, cls, text) => {\n  const item = document.createElement(tag);\n  if (cls) item.className = cls;\n  if (text !== undefined) item.textContent = text;\n  return item;\n};\nconst delay = ms => new Promise(resolve => setTimeout(resolve, ms));\nconst invited = new URL(location.href).searchParams.get(\"room\")?.toUpperCase();\nlet profile = {name: \"ゲスト\", avatar: \"\"};\ntry { Object.assign(profile, JSON.parse(localStorage.getItem(\"river.profile\")) || {}); } catch {}\nlet draft = \"\", photoWork = 0, session = null, state = null, seen = 0, lastMove = -1, busy = false, muted = false, voiceBusy = false, voiceVersion = 0;\nconst avatarCache = new Map();\n\nfunction roomPath(code, endpoint) {\n  return \"/api/rooms/\" + code + \"/\" + endpoint;\n}\nasync function request(path, data, token, signal) {\n  const headers = {};\n  if (token) headers.Authorization = \"Bearer \" + token;\n  if (data !== undefined) headers[\"Content-Type\"] = \"application/json\";\n  let response;\n  try {\n    response = await fetch(path, {method: data === undefined ? \"GET\" : \"POST\",\n      headers, body: data === undefined ? undefined : JSON.stringify(data), signal});\n  } catch (error) {\n    if (error.name === \"AbortError\") throw error;\n    throw Error(\"サーバーにつながりません。接続を確認してください。\");\n  }\n  const type = response.headers.get(\"content-type\") || \"\";\n  const result = type.startsWith(\"application/json\") ? await response.json() : await response.blob();\n  if (!response.ok) throw Object.assign(Error(result.error || \"通信エラーが発生しました。\"), {status: response.status});\n  return result;\n}\n\nasync function command(type, fields = {}) {\n  const current = session;\n  if (!current) throw Error(\"ルームに参加してください。\");\n  const result = await request(roomPath(current.code, \"command\"), {type, ...fields}, current.token);\n  if (session === current && type !== \"leave\") applyState(result.state);\n  return result;\n}\n\nconst voice = new RoomVoice({\n  container: $(\"remoteAudio\"),\n  config: () => request(roomPath(session.code, \"ice\"), undefined, session.token),\n  send: async data => session && request(roomPath(session.code, \"signal\"), data, session.token),\n  report: text => { $(\"voiceStatus\").textContent = text; },\n  playback: blocked => { $(\"unlockVoice\").hidden = !blocked; },\n  volume: () => audioSettings.voiceVolume / 100\n});\n\nfunction setAvatar(node, url) {\n  node.replaceChildren(url ? Object.assign(document.createElement(\"img\"), {src: url, alt: \"\"}) : \"♠\");\n}\nfunction updateProfile() {\n  $(\"previewName\").textContent = profile.name;\n  setAvatar($(\"previewAvatar\"), profile.avatar);\n}\nfunction fetchAvatar(p, node) {\n  const current = session;\n  if (!p.avatar || !current) return;\n  const previous = avatarCache.get(p.id);\n  if (previous?.revision === p.avatarRev) {\n    void previous.promise.then(url => { if (url && node.isConnected) setAvatar(node, url); });\n    return;\n  }\n  if (previous?.url) URL.revokeObjectURL(previous.url);\n  const entry = {revision: p.avatarRev};\n  entry.promise = request(roomPath(current.code, \"avatar\") + \"?id=\" + p.id, undefined, current.token)\n    .then(blob => {\n      if (session !== current || avatarCache.get(p.id) !== entry) return;\n      entry.url = URL.createObjectURL(blob);\n      if (node.isConnected) setAvatar(node, entry.url);\n      return entry.url;\n    }).catch(() => { if (avatarCache.get(p.id) === entry) avatarCache.delete(p.id); });\n  avatarCache.set(p.id, entry);\n}\n\nfunction card(card, covered) {\n  const tile = el(\"span\", \"card\");\n  const icon = el(\"i\");\n  icon.setAttribute(\"aria-hidden\", \"true\");\n  tile.setAttribute(\"role\", \"img\");\n  if (!card) {\n    tile.classList.add(covered ? \"back\" : \"empty\");\n    tile.setAttribute(\"aria-label\", covered ? \"伏せ札\" : \"未公開\");\n    icon.textContent = covered ? \"♠\" : \"◇\";\n  } else {\n    if (card.suit === 1 || card.suit === 2) tile.classList.add(\"red\");\n    const rank = el(\"b\", \"\", ranks[card.rank]);\n    rank.setAttribute(\"aria-hidden\", \"true\");\n    tile.append(rank);\n    icon.textContent = suits[card.suit];\n    tile.setAttribute(\"aria-label\", suitNames[card.suit] + \"の\" + ranks[card.rank]);\n  }\n  tile.append(icon);\n  return tile;\n}\n\nfunction seat(p, own = false) {\n  const node = el(\"div\", \"room-seat\" + (p.folded ? \" folded\" : \"\") + (p.id === state.turn ? \" current\" : \"\"));\n  const line = el(\"div\", \"seatline\");\n  const avatar = el(\"span\", \"avatar\", p.cpu ? \"♣\" : \"♠\");\n  fetchAvatar(p, avatar);\n  const info = el(\"div\");\n  const name = el(\"div\", \"seatname\", p.name + (own ? \"（自分）\" : \"\"));\n  if (p.dealer) {\n    const tag = el(\"span\", \"dealer\", \"D\");\n    tag.setAttribute(\"aria-label\", \"ディーラー\");\n    name.append(\" \", tag);\n  }\n  info.append(name, el(\"div\", \"stack\", number(p.stack) + \" チップ\" + (p.online ? \"\" : \" ・ 離席中\")));\n  if (p.voice && !own) info.append(el(\"div\", \"online-voice\", \"通話参加中\"));\n  line.append(avatar, info);\n  const cards = el(\"div\", \"cards\");\n  if (p.inHand) cards.append(card(p.hole[0], true), card(p.hole[1], true));\n  const bet = el(\"div\", \"bet\", p.rank || (p.folded ? \"フォールド\" :\n    state.phase === \"play\" && p.bet ? \"賭け金 \" + number(p.bet) : \"\"));\n  if (own) node.append(cards, line, bet);\n  else node.append(line, cards, bet);\n  if (p.cpu && state.me === state.host && state.phase !== \"play\") {\n    const remove = el(\"button\", \"ghost remove\", \"外す\");\n    remove.setAttribute(\"aria-label\", p.name + \"を外す\");\n    remove.onclick = () => run(\"cpuRemove\", {id: p.id});\n    node.append(remove);\n  }\n  return node;\n}\n\nfunction renderSize() {\n  const target = Number($(\"size\").value);\n  $(\"amount\").value = number(target);\n  const me = state?.players.find(p => p.id === state.me);\n  $(\"raise\").textContent = (target === me?.bet + me?.stack ? \"オールイン\" :\n    state?.players.some(p => !p.folded && p.bet > 0) ? \"レイズ\" : \"ベット\") + \" \" + number(target);\n}\nfunction render() {\n  if (!state) return;\n  const me = state.players.find(p => p.id === state.me);\n  const members = state.players.filter(p => p.id !== state.me);\n  const playing = state.phase === \"play\";\n  const host = state.host === state.me;\n  $(\"roomCode\").textContent = state.code;\n  $(\"hand\").textContent = state.hand ? \"ハンド \" + state.hand : \"参加者 \" + state.players.length + \" / 6\";\n  $(\"streets\").replaceChildren(...(state.hand ? streets.map((name, i) => {\n    const item = el(\"li\", i === state.street ? \"active\" : \"\", name);\n    if (i === state.street) item.setAttribute(\"aria-current\", \"step\");\n    return item;\n  }) : []));\n  $(\"pot\").textContent = number(state.pot);\n  $(\"board\").replaceChildren(...Array.from({length: 5}, (_, i) => card(state.board[i], false)));\n  $(\"seats\").replaceChildren(...members.map(p => seat(p)));\n  $(\"ownSeat\").replaceChildren(...(me ? [seat(me, true)] : []));\n  const current = state.players.find(p => p.id === state.turn);\n  $(\"status\").textContent = playing ? (state.turn === state.me ? \"あなたの番です\" : current?.name + \"の番です\") :\n    state.phase === \"result\" ? state.result.map(p => p.name + \" ＋\" + number(p.amount)).join(\" ／ \") || \"ハンド終了\" : \"参加者を待っています\";\n  $(\"log\").replaceChildren(...state.events.map(event => el(\"li\", \"\", event.text)));\n  const legal = state.legal;\n  $(\"actions\").hidden = !playing;\n  $(\"start-actions\").hidden = playing || !host;\n  $(\"start\").textContent = state.hand ? \"次のハンド\" : \"対戦を始める\";\n  $(\"start\").disabled = busy || state.players.filter(p => p.online).length < 2;\n  $(\"addCpu\").disabled = busy || state.players.length >= 6;\n  $(\"waitingText\").textContent = playing ? (legal ? \"\" : \"アクションを待っています\") :\n    !host ? \"ホストがハンドを開始するまでお待ちください。\" :\n    state.players.filter(p => p.online).length < 2 ? \"友達を招待するか、CPUを追加してください。\" : \"\";\n  $(\"fold\").disabled = $(\"call\").disabled = busy || !legal;\n  $(\"raise\").disabled = $(\"size\").disabled = $(\"max\").disabled = busy || !legal?.canRaise;\n  $(\"call\").textContent = legal?.due ? \"コール \" + number(legal.due) : \"チェック\";\n  $(\"wager\").hidden = !legal?.canRaise;\n  if (legal?.canRaise) {\n    $(\"size\").min = legal.min;\n    $(\"size\").max = legal.max;\n    if (state.move !== lastMove) $(\"size\").value = legal.min;\n    renderSize();\n  } else $(\"raise\").textContent = \"レイズ\";\n  lastMove = state.move;\n  countdown();\n}\n\nfunction countdown() {\n  $(\"deadline\").textContent = state?.phase === \"play\" && state.turn === state.me ?\n    \"残り \" + Math.max(0, Math.ceil((state.deadline - Date.now()) / 1000)) + \" 秒\" : \"\";\n}\nsetInterval(countdown, 250);\n\nfunction audioEvents(events) {\n  const fresh = events.filter(entry => entry.id > seen);\n  if (!fresh.length) return;\n  seen = fresh[0].id;\n  const action = fresh.find(e => e.type !== \"timeout\");\n  if (!action) return;\n  playCue(action.type);\n  if (action.type === \"win\") speak(\"ハンド終了\");\n  else if (action.type === \"deal\") speak(action.text.startsWith(\"ハンド\") ? \"ハンドを開始します\" : action.text);\n  else speak(action.text.split(\"　\").at(-1).replace(/ [0-9]+$/, \"\"));\n}\nfunction applyState(next, quiet = false) {\n  if (!next || (state && next.rev < state.rev)) return;\n  state = next;\n  if (quiet) seen = state.events[0]?.id || 0;\n  else audioEvents(state.events);\n  render();\n  if (voice.stream && !voiceBusy && voice.epoch && !state.players.find(p => p.id === state.me)?.voice) {\n    voice.close();\n    updateVoiceControls();\n    $(\"voiceStatus\").textContent = \"通話が切断されました。再参加できます。\";\n  } else if (voice.stream) voice.sync(state);\n}\n\nasync function watch(active) {\n  let after = 0;\n  while (session === active) {\n    try {\n      const data = await request(roomPath(active.code, \"state\") + \"?rev=\" + (state?.rev ?? -1) + \"&after=\" + after,\n        undefined, active.token, active.controller.signal);\n      if (session !== active) return;\n      $(\"network\").textContent = \"\";\n      applyState(data.state);\n      for (const signal of data.signals) {\n        after = Math.max(after, signal.id);\n        voice.accept(signal);\n      }\n    } catch (error) {\n      if (session !== active) return;\n      if (error.status === 401 || error.status === 404) {\n        enterHome(error.message);\n        return;\n      }\n      $(\"network\").textContent = \"再接続中…\";\n      await delay(1400);\n    }\n  }\n}\nfunction enterRoom(code, token, next) {\n  session = {code, token, controller: new AbortController()};\n  try { sessionStorage.setItem(\"river.\" + code, token); } catch {}\n  history.replaceState(null, \"\", \"/?room=\" + code);\n  $(\"home\").hidden = true;\n  $(\"room\").hidden = false;\n  state = null;\n  seen = 0;\n  lastMove = -1;\n  applyState(next, true);\n  void watch(session);\n  if (next?.players.find(p => p.id === next.me)?.voice) void command(\"voice\", {enabled: false}).catch(() => {});\n}\nfunction enterHome(error = \"\") {\n  const old = session;\n  session = state = null;\n  voiceVersion++;\n  voiceBusy = false;\n  voice.close();\n  updateVoiceControls();\n  old?.controller.abort();\n  for (const item of avatarCache.values()) if (item.url) URL.revokeObjectURL(item.url);\n  avatarCache.clear();\n  if (old) {\n    try { sessionStorage.removeItem(\"river.\" + old.code); } catch {}\n  }\n  history.replaceState(null, \"\", \"/\");\n  $(\"room\").hidden = true;\n  $(\"home\").hidden = false;\n  $(\"roomError\").textContent = \"\";\n  $(\"network\").textContent = \"\";\n  $(\"homeError\").textContent = error;\n}\nasync function join(create) {\n  if (busy) return;\n  unlockAudio();\n  const code = $(\"code\").value.trim().toUpperCase();\n  if (!create && !/^[0-9A-F]{10}$/.test(code)) {\n    $(\"homeError\").textContent = \"招待コードを確認してください。\";\n    return;\n  }\n  busy = $(\"createRoom\").disabled = $(\"joinRoom\").disabled = true;\n  $(\"homeError\").textContent = \"\";\n  try {\n    const data = await request(create ? \"/api/rooms\" : roomPath(code, \"join\"), profile);\n    enterRoom(data.state.code, data.token, data.state);\n  } catch (error) {\n    $(\"homeError\").textContent = error.message;\n  } finally {\n    busy = $(\"createRoom\").disabled = $(\"joinRoom\").disabled = false;\n    render();\n  }\n}\n\nasync function run(type, fields) {\n  if (busy || !session) return;\n  busy = true;\n  $(\"roomError\").textContent = \"\";\n  render();\n  try {\n    await command(type, fields);\n    if (type === \"leave\") enterHome();\n  } catch (error) {\n    $(\"roomError\").textContent = error.message;\n  } finally {\n    busy = false;\n    render();\n  }\n}\n\n$(\"roomForm\").onsubmit = event => { event.preventDefault(); void join(false); };\n$(\"createRoom\").onclick = () => join(true);\n$(\"start\").onclick = () => run(\"start\");\n$(\"addCpu\").onclick = () => run(\"cpuAdd\");\n$(\"leave\").onclick = () => run(\"leave\");\nfor (const [id, action] of [[\"fold\",\"fold\"], [\"call\",\"call\"], [\"raise\",\"raise\"]]) {\n  $(id).onclick = () => run(\"action\", {move: state.move, action, amount: Number($(\"size\").value)});\n}\n$(\"size\").oninput = renderSize;\n$(\"max\").onclick = () => { $(\"size\").value = $(\"size\").max; renderSize(); };\nfor (const button of document.querySelectorAll(\"[data-close]\")) button.onclick = () => button.closest(\"dialog\").close();\n$(\"invite\").onclick = () => {\n  $(\"inviteUrl\").value = location.origin + \"/?room=\" + state.code;\n  $(\"copyStatus\").textContent = \"\";\n  $(\"inviteDialog\").showModal();\n};\n$(\"copyInvite\").onclick = async () => {\n  try {\n    await navigator.clipboard.writeText($(\"inviteUrl\").value);\n    $(\"copyStatus\").textContent = \"リンクをコピーしました。\";\n  } catch {\n    $(\"inviteUrl\").select();\n    $(\"copyStatus\").textContent = \"表示されたURLをコピーしてください。\";\n  }\n};\n\nfunction openProfile() {\n  $(\"name\").value = profile.name;\n  $(\"photo\").value = \"\";\n  $(\"profileError\").textContent = \"\";\n  $(\"saveProfile\").disabled = false;\n  draft = profile.avatar;\n  setAvatar($(\"draftAvatar\"), draft);\n  $(\"profileDialog\").showModal();\n}\n$(\"openProfile\").onclick = $(\"editProfile\").onclick = openProfile;\n$(\"profileDialog\").addEventListener(\"close\", () => { photoWork++; });\n$(\"removePhoto\").onclick = () => {\n  photoWork++;\n  draft = $(\"photo\").value = \"\";\n  setAvatar($(\"draftAvatar\"), \"\");\n  $(\"saveProfile\").disabled = false;\n};\n$(\"photo\").onchange = async () => {\n  const file = $(\"photo\").files[0];\n  if (!file) return;\n  const job = ++photoWork;\n  $(\"saveProfile\").disabled = true;\n  $(\"profileError\").textContent = \"\";\n  const url = URL.createObjectURL(file);\n  try {\n    const image = new Image();\n    image.src = url;\n    await image.decode();\n    if (photoWork !== job) return;\n    const width = Math.min(image.naturalWidth, image.naturalHeight);\n    const canvas = document.createElement(\"canvas\");\n    canvas.width = canvas.height = 144;\n    const ctx = canvas.getContext(\"2d\");\n    ctx.fillStyle = \"#1d3029\";\n    ctx.fillRect(0, 0, 144, 144);\n    ctx.drawImage(image, (image.naturalWidth - width) / 2, (image.naturalHeight - width) / 2, width, width, 0, 0, 144, 144);\n    draft = canvas.toDataURL(\"image/jpeg\", .82);\n    setAvatar($(\"draftAvatar\"), draft);\n  } catch {\n    if (photoWork === job) $(\"profileError\").textContent = \"写真を開けませんでした。別の画像を選んでください。\";\n  } finally {\n    URL.revokeObjectURL(url);\n    if (photoWork === job) $(\"saveProfile\").disabled = false;\n  }\n};\n$(\"profileForm\").onsubmit = async event => {\n  event.preventDefault();\n  if ($(\"saveProfile\").disabled) return;\n  const name = $(\"name\").value.replace(/[\\p{Cc}\\p{Cf}]/gu, \"\").trim();\n  if (!name || Array.from(name).length > 18) {\n    $(\"profileError\").textContent = \"ニックネームを1〜18文字で入力してください。\";\n    return;\n  }\n  const details = {name, avatar: draft};\n  $(\"saveProfile\").disabled = true;\n  try {\n    if (session) await command(\"profile\", details);\n    profile = details;\n    try { localStorage.setItem(\"river.profile\", JSON.stringify(profile)); } catch {}\n    updateProfile();\n    $(\"profileDialog\").close();\n  } catch (error) {\n    $(\"profileError\").textContent = error.message;\n  } finally {\n    $(\"saveProfile\").disabled = false;\n  }\n};\n\nfor (const id of [\"sfxOn\", \"dealerOn\", \"musicOn\", \"volume\", \"voiceVolume\"]) {\n  const input = $(id);\n  const isToggle = input.type === \"checkbox\";\n  if (isToggle) input.checked = audioSettings[id];\n  else input.value = audioSettings[id];\n  input.oninput = () => {\n    audioSettings[id] = isToggle ? input.checked : Number(input.value);\n    unlockAudio();\n    applyAudio();\n    voice.setVolume();\n  };\n}\n$(\"openAudio\").onclick = () => { unlockAudio(); $(\"audioDialog\").showModal(); };\n$(\"testAudio\").onclick = () => {\n  unlockAudio();\n  playCue(\"call\", true);\n  $(\"audioHint\").textContent = speak(\"テキサスホールデム。あなたの番です。\", true) ?\n    \"効果音と日本語音声を再生します。\" : \"端末の日本語読み上げ音声を有効にしてください。\";\n};\n\nfunction updateVoiceControls() {\n  $(\"voiceJoin\").disabled = voiceBusy;\n  $(\"voiceJoin\").textContent = voice.stream ? \"通話を退出\" : \"通話に参加\";\n  $(\"mute\").hidden = !voice.stream;\n  $(\"mute\").textContent = muted ? \"ミュート解除\" : \"ミュート\";\n  $(\"mute\").setAttribute(\"aria-pressed\", String(muted));\n  if (!voice.stream) {\n    $(\"voiceStatus\").textContent = \"参加するとマイクの許可画面が開きます。\";\n    $(\"unlockVoice\").hidden = true;\n  }\n}\n$(\"voiceJoin\").onclick = async () => {\n  if (!session || voiceBusy) return;\n  unlockAudio();\n  const current = session;\n  const version = ++voiceVersion;\n  voiceBusy = true;\n  $(\"voiceJoin\").disabled = true;\n  let errorText = \"\";\n  try {\n    if (voice.stream) {\n      voice.close();\n      await command(\"voice\", {enabled: false});\n    } else {\n      $(\"voiceStatus\").textContent = \"マイクの許可を待っています…\";\n      await voice.open();\n      if (version !== voiceVersion || session !== current) { voice.close(); return; }\n      muted = false;\n      await command(\"voice\", {enabled: true});\n    }\n  } catch (error) {\n    voice.close();\n    errorText = error.name === \"NotAllowedError\" ? \"マイクへのアクセスを許可すると通話できます。\" : error.message;\n  } finally {\n    if (version === voiceVersion) {\n      voiceBusy = false;\n      updateVoiceControls();\n      if (errorText) $(\"voiceStatus\").textContent = errorText;\n    }\n  }\n};\n$(\"mute\").onclick = () => {\n  muted = !muted;\n  voice.setMuted(muted);\n  updateVoiceControls();\n};\n$(\"unlockVoice\").onclick = () => { void voice.tryPlayback(); };\ndocument.addEventListener(\"pointerdown\", unlockAudio, {once: true});\n\nupdateProfile();\nif (invited && /^[0-9A-F]{10}$/.test(invited)) {\n  $(\"code\").value = invited;\n  let saved;\n  try { saved = sessionStorage.getItem(\"river.\" + invited); } catch {}\n  if (saved) {\n    busy = $(\"createRoom\").disabled = $(\"joinRoom\").disabled = true;\n    try {\n      const data = await request(roomPath(invited, \"state\") + \"?rev=-1\", undefined, saved);\n      enterRoom(invited, saved, data.state);\n    } catch (error) {\n      enterHome(error.message);\n    } finally {\n      busy = $(\"createRoom\").disabled = $(\"joinRoom\").disabled = false;\n      render();\n    }\n  }\n}\n",
  "/audio.mjs": "const defaults = {sfxOn: true, dealerOn: true, musicOn: false, volume: 65, voiceVolume: 85};\nexport const audioSettings = {...defaults};\ntry { Object.assign(audioSettings, JSON.parse(localStorage.getItem(\"river.audio\")) || {}); } catch {}\nlet context, master, musicBus, interval, index = 0, next = 0;\nconst bpm = 86;\nconst beat = 60 / bpm;\nconst progression = [[50, 57, 60, 65], [55, 62, 65, 69], [48, 55, 59, 64], [57, 64, 67, 72]];\nconst hz = note => 440 * 2 ** ((note - 69) / 12);\n\nexport function unlockAudio() {\n  const Audio = window.AudioContext || window.webkitAudioContext;\n  if (!Audio) return;\n  if (!context) {\n    context = new Audio();\n    master = context.createGain();\n    musicBus = context.createGain();\n    musicBus.connect(master);\n    master.connect(context.destination);\n  }\n  void context.resume().catch(() => {});\n  applyAudio();\n}\n\nfunction tone(frequency, when, length, strength, waveform, bus, endFrequency = frequency) {\n  const oscillator = context.createOscillator();\n  const gain = context.createGain();\n  oscillator.type = waveform;\n  oscillator.frequency.setValueAtTime(frequency, when);\n  oscillator.frequency.exponentialRampToValueAtTime(endFrequency, when + length);\n  gain.gain.setValueAtTime(0.0001, when);\n  gain.gain.exponentialRampToValueAtTime(strength, when + Math.min(length / 4, .028));\n  gain.gain.exponentialRampToValueAtTime(.0001, when + length);\n  oscillator.connect(gain).connect(bus);\n  oscillator.start(when);\n  oscillator.stop(when + length + .01);\n}\n\nfunction musicTick() {\n  if (context.state !== \"running\") return;\n  if (next < context.currentTime) next = context.currentTime + .025;\n  while (next < context.currentTime + .22) {\n    const chord = progression[Math.floor(index / 8) % progression.length];\n    const step = index++ % 8;\n    if (step === 0 || step === 4) tone(hz(chord[step === 0 ? 0 : 1] - 12), next, .38, .115, \"sine\", musicBus);\n    if (step === 1 || step === 5) chord.slice(1).forEach((note, i) => tone(hz(note), next + i * .022, .43, .055, \"triangle\", musicBus));\n    if (step === 3 || step === 7) tone(hz(chord[step === 3 ? 2 : 3] + 12), next, .23, .044, \"sine\", musicBus);\n    next += beat * (step % 2 ? .37 : .63);\n  }\n}\n\nexport function applyAudio() {\n  try { localStorage.setItem(\"river.audio\", JSON.stringify(audioSettings)); } catch {}\n  if (!audioSettings.dealerOn) window.speechSynthesis?.cancel();\n  if (!context) return;\n  master.gain.setTargetAtTime(audioSettings.volume / 100, context.currentTime, .035);\n  musicBus.gain.setTargetAtTime(audioSettings.musicOn ? .44 : 0, context.currentTime, .04);\n  if (audioSettings.musicOn && !interval) {\n    next = context.currentTime + .05;\n    interval = setInterval(musicTick, 100);\n    musicTick();\n  } else if (!audioSettings.musicOn && interval) {\n    clearInterval(interval);\n    interval = null;\n  }\n}\n\nexport function speak(text, repeat = false) {\n  if ((!audioSettings.dealerOn && !repeat) || !window.speechSynthesis || !window.SpeechSynthesisUtterance) return false;\n  const japanese = speechSynthesis.getVoices().find(voice => /^ja(?:-|_)/i.test(voice.lang));\n  if (!japanese && speechSynthesis.getVoices().length) return false;\n  const line = new SpeechSynthesisUtterance(text);\n  line.lang = \"ja-JP\";\n  if (japanese) line.voice = japanese;\n  line.rate = .95;\n  line.volume = audioSettings.volume / 100;\n  speechSynthesis.cancel();\n  speechSynthesis.speak(line);\n  return true;\n}\n\nexport function playCue(type, forced = false) {\n  if (!context || context.state !== \"running\" || (!audioSettings.sfxOn && !forced)) return;\n  const now = context.currentTime;\n  if (type === \"deal\") {\n    for (let i = 0; i < 3; i++) tone(260 + i * 60, now + i * .055, .065, .08, \"triangle\", master, 100);\n  } else if (type === \"win\") {\n    [60, 64, 67, 72].forEach((note, i) => tone(hz(note), now + i * .085, .34, .1, \"sine\", master));\n  } else if (type === \"raise\" || type === \"call\") {\n    tone(1500, now, .057, .07, \"triangle\", master, 520);\n    tone(980, now + .041, .071, .05, \"triangle\", master, 370);\n  } else if (type === \"check\" || type === \"fold\") {\n    tone(320, now, .07, .07, \"triangle\", master, 106);\n  }\n}\n",
  "/voice.mjs": "export class RoomVoice {\n  constructor({container, config, send, report, playback, volume}) {\n    Object.assign(this, {container, config, send, report, playback, volume});\n    this.peers = new Map();\n    this.stream = null;\n    this.epoch = null;\n  }\n  async open() {\n    if (!window.isSecureContext || !navigator.mediaDevices?.getUserMedia || !window.RTCPeerConnection) {\n      throw Error(\"通話にはHTTPSとマイクに対応したブラウザが必要です。\");\n    }\n    if (this.stream) return;\n    const stream = await navigator.mediaDevices.getUserMedia({\n      audio: {echoCancellation: true, noiseSuppression: true, autoGainControl: true}, video: false\n    });\n    try {\n      this.iceServers = (await this.config()).iceServers;\n      this.stream = stream;\n    } catch (error) {\n      stream.getTracks().forEach(track => track.stop());\n      throw error;\n    }\n  }\n  close() {\n    this.stream?.getTracks().forEach(track => track.stop());\n    this.stream = this.epoch = null;\n    for (const id of this.peers.keys()) this.drop(id);\n  }\n  drop(id) {\n    const peer = this.peers.get(id);\n    if (!peer) return;\n    this.peers.delete(id);\n    peer.pc.close();\n    peer.audio.srcObject = null;\n    peer.audio.remove();\n  }\n  async tryPlayback() {\n    const results = await Promise.allSettled([...this.peers.values()].filter(p => p.audio.srcObject).map(p => p.audio.play()));\n    this.playback(results.some(result => result.status === \"rejected\"));\n  }\n  setMuted(muted) {\n    this.stream?.getAudioTracks().forEach(track => { track.enabled = !muted; });\n  }\n  setVolume() {\n    for (const peer of this.peers.values()) peer.audio.volume = this.volume();\n  }\n  status() {\n    const peers = [...this.peers.values()];\n    const connected = peers.filter(p => p.pc.connectionState === \"connected\").length;\n    const failed = peers.some(p => p.pc.connectionState === \"failed\");\n    this.report(failed ? \"一部の相手と接続できません。通話に入り直せます。\" :\n      connected ? connected + \"人と通話中\" : peers.length ? \"友達と接続しています…\" : \"友達の通話参加を待っています。\");\n  }\n  create(member, initiator) {\n    const pc = new RTCPeerConnection({iceServers: this.iceServers});\n    const audio = document.createElement(\"audio\");\n    audio.autoplay = true;\n    audio.playsInline = true;\n    audio.volume = this.volume();\n    audio.setAttribute(\"aria-label\", member.name + \"の音声\");\n    this.container.append(audio);\n    const epoch = this.epoch;\n    const relay = data => this.send({to: member.id, epoch: member.voice, fromEpoch: epoch, ...data});\n    const peer = {pc, audio, relay, epoch: member.voice, queuedIce: [], work: Promise.resolve()};\n    this.peers.set(member.id, peer);\n    for (const track of this.stream.getAudioTracks()) pc.addTrack(track, this.stream);\n    pc.ontrack = event => {\n      audio.srcObject = event.streams[0] || new MediaStream([event.track]);\n      void this.tryPlayback();\n    };\n    pc.onicecandidate = event => {\n      if (event.candidate && this.peers.get(member.id) === peer) {\n        void relay({candidate: event.candidate.toJSON()}).catch(() => {});\n      }\n    };\n    pc.onconnectionstatechange = () => { if (this.peers.get(member.id) === peer) this.status(); };\n    if (initiator) peer.work = (async () => {\n      await pc.setLocalDescription(await pc.createOffer());\n      await relay({description: pc.localDescription.toJSON()});\n    })().catch(() => { if (this.peers.get(member.id) === peer) this.report(\"通話の接続に失敗しました。\"); });\n  }\n  sync(state) {\n    if (!this.stream) return;\n    const epoch = state.players.find(p => p.id === state.me)?.voice;\n    if (this.epoch !== epoch) {\n      for (const id of this.peers.keys()) this.drop(id);\n      this.epoch = epoch;\n    }\n    if (!epoch) return;\n    const members = state.players.filter(p => p.id !== state.me && p.voice && p.online);\n    for (const [id, peer] of this.peers) {\n      if (!members.some(p => p.id === id && p.voice === peer.epoch)) this.drop(id);\n    }\n    for (const member of members) {\n      if (!this.peers.has(member.id)) this.create(member, state.me < member.id);\n    }\n    this.status();\n  }\n  accept(message) {\n    const peer = this.peers.get(message.from);\n    if (!peer || peer.epoch !== message.fromEpoch || this.epoch !== message.epoch) return;\n    peer.work = peer.work.then(async () => {\n      const {pc} = peer;\n      if (pc.signalingState === \"closed\") return;\n      if (message.description) {\n        await pc.setRemoteDescription(message.description);\n        for (const candidate of peer.queuedIce.splice(0)) await pc.addIceCandidate(candidate).catch(() => {});\n        if (message.description.type === \"offer\") {\n          await pc.setLocalDescription(await pc.createAnswer());\n          await peer.relay({description: pc.localDescription.toJSON()});\n        }\n      } else if (pc.remoteDescription) await pc.addIceCandidate(message.candidate);\n      else peer.queuedIce.push(message.candidate);\n    }).catch(() => { if (this.peers.get(message.from) === peer) this.report(\"通話の接続に失敗しました。\"); });\n  }\n}\n",
  "/poker-core.mjs": "const suits = [\"♠\", \"♥\", \"♦\", \"♣\"];\nconst suitNames = [\"スペード\", \"ハート\", \"ダイヤ\", \"クラブ\"];\nconst ranks = [\"\", \"\", \"2\", \"3\", \"4\", \"5\", \"6\", \"7\", \"8\", \"9\", \"10\", \"J\", \"Q\", \"K\", \"A\"];\nconst role = [\"ハイカード\", \"ワンペア\", \"ツーペア\", \"スリーカード\", \"ストレート\", \"フラッシュ\", \"フルハウス\", \"フォーカード\", \"ストレートフラッシュ\", \"ロイヤルフラッシュ\"];\nconst streets = [\"プリフロップ\", \"フロップ\", \"ターン\", \"リバー\"];\nconst cards = Array.from({length:52}, (_, id) => ({id, rank:2 + id % 13, suit:Math.floor(id / 13)}));\nconst number = value => value.toLocaleString(\"ja-JP\");\nfunction compare(a, b) {\n  for (let i = 0; i < a.length; i++) {\n    if (a[i] !== b[i]) return Math.sign(a[i] - b[i]);\n  }\n  return 0;\n}\nfunction five(group) {\n  const values = group.map(card => card.rank).sort((a, b) => b - a);\n  const counts = new Map();\n  for (const value of values) counts.set(value, (counts.get(value) || 0) + 1);\n  const order = [...counts].sort((a, b) => b[1] - a[1] || b[0] - a[0]);\n  const flush = group.every(card => card.suit === group[0].suit);\n  const wheel = values.join(\",\") === \"14,5,4,3,2\";\n  const straight = counts.size === 5 && (values[0] - values[4] === 4 || wheel);\n  const top = wheel ? 5 : values[0];\n  const [first, second] = order;\n  const orderedRanks = order.map(([value]) => value);\n  if (straight && flush) return [top === 14 ? 9 : 8, top];\n  if (first[1] === 4) return [7, ...orderedRanks];\n  if (first[1] === 3 && second[1] === 2) return [6, ...orderedRanks];\n  if (flush) return [5, ...values];\n  if (straight) return [4, top];\n  if (first[1] === 3) return [3, ...orderedRanks];\n  if (first[1] === 2) return [second[1] === 2 ? 2 : 1, ...orderedRanks];\n  return [0, ...values];\n}\nfunction best(group) {\n  let score = [-1];\n  for (let a = 0; a < group.length - 4; a++)\n    for (let b = a + 1; b < group.length - 3; b++)\n      for (let c = b + 1; c < group.length - 2; c++)\n        for (let d = c + 1; d < group.length - 1; d++)\n          for (let e = d + 1; e < group.length; e++) {\n            const candidate = five([group[a], group[b], group[c], group[d], group[e]]);\n            if (compare(candidate, score) > 0) score = candidate;\n          }\n  return score;\n}\n\nexport { suits, suitNames, ranks, role, streets, cards, number, compare, best };\n"
}).map(([path, body]) => [path, Buffer.from(body, "utf8")]));
const iceServers = process.env.ICE_SERVERS_JSON
  ? JSON.parse(process.env.ICE_SERVERS_JSON)
  : [{urls: "stun:stun.l.google.com:19302"}];

function send(res, status, data, type = "application/json; charset=utf-8") {
  if (res.destroyed) return;
  res.writeHead(status, {"Content-Type": type});
  res.end(type.startsWith("application/json") ? JSON.stringify(data) : data);
}

async function payload(req) {
  if (!req.headers["content-type"]?.startsWith("application/json")) throw fail(415, "JSONを指定してください。");
  const parts = [];
  let size = 0;
  for await (const part of req) {
    size += part.length;
    if (size > 65536) throw fail(413, "送信データが大きすぎます。");
    parts.push(part);
  }
  let value;
  try { value = JSON.parse(Buffer.concat(parts).toString("utf8")); } catch { throw fail(400, "入力を確認してください。"); }
  if (!value || typeof value !== "object" || Array.isArray(value)) throw fail(400, "入力を確認してください。");
  return value;
}

function profile(body) {
  const name = (typeof body.name === "string" ? body.name : "").replace(/[\p{Cc}\p{Cf}]/gu, "").trim();
  const avatar = body.avatar || "";
  if (Array.from(name).length > 18 || !name) throw fail(400, "ニックネームを1〜18文字で入力してください。");
  if (typeof avatar !== "string" || avatar.length > 54000 ||
      (avatar && !/^data:image\/jpeg;base64,\/9j\/[A-Za-z0-9+/=]+$/.test(avatar))) {
    throw fail(400, "写真を選び直してください。");
  }
  return {name, avatar};
}

function addPlayer(room, details, cpu = false) {
  if (room.players.length >= 6) throw fail(409, "ルームは満席です。");
  const player = {
    ...details, id: hex(8), token: cpu ? null : hex(32), cpu, stack: 1000, avatarRev: 1,
    online: true, lastSeen: Date.now(), left: false, inHand: false, folded: false,
    bet: 0, total: 0, hole: [], rank: null, voice: null, signals: []
  };
  room.players.push(player);
  if (!room.host && !cpu) room.host = player.id;
  return player;
}

function remove(room, p) {
  const i = room.players.indexOf(p);
  if (i <= room.dealer) room.dealer--;
  room.players.splice(i, 1);
}

function chooseHost(room) {
  if (room.players.some(p => p.id === room.host && p.online && !p.left)) return;
  const replacement = room.players.find(p => !p.cpu && p.online && !p.left);
  if (replacement) room.host = replacement.id;
}

function update(room) {
  room.rev++;
  for (const wake of room.waiters) wake();
}

function authenticate(req, room) {
  const auth = req.headers.authorization;
  return auth && room.players.find(p => !p.left && p.token && "Bearer " + p.token === auth);
}

function online(room, p) {
  p.lastSeen = room.touched = Date.now();
  if (p.online) return;
  p.online = true;
  chooseHost(room);
  update(room);
}

function wait(room, res) {
  return new Promise(resolve => {
    const wake = () => {
      clearTimeout(timer);
      room.waiters.delete(wake);
      res.off("close", wake);
      resolve();
    };
    const timer = setTimeout(wake, 12000);
    room.waiters.add(wake);
    res.once("close", wake);
  });
}

function start(room) {
  if (room.phase === "play") throw fail(409, "ハンドの終了をお待ちください。");
  const seated = room.players.filter(p => p.online && !p.left);
  if (seated.length < 2) throw fail(409, "対戦には2人以上必要です。");
  for (const p of [...room.players]) if (p.left) remove(room, p);
  startHand(room, seated);
}

function handleCommand(room, p, body) {
  switch (body.type) {
    case "action":
      if (room.move !== body.move || !act(room, p, body.action, body.amount)) throw fail(409, "今はその操作ができません。");
      break;
    case "start":
    case "cpuAdd":
    case "cpuRemove":
      if (room.host !== p.id) throw fail(403, "ルームを管理できるのはホストです。");
      if (body.type === "start") start(room);
      else if (room.phase === "play") throw fail(409, "ハンドの終了をお待ちください。");
      else if (body.type === "cpuAdd") {
        const used = new Set(room.players.map(member => member.name));
        let i = 1;
        while (used.has("CPU " + i)) i++;
        addPlayer(room, {name: "CPU " + i, avatar: ""}, true);
      } else {
        const cpu = room.players.find(member => member.id === body.id && member.cpu);
        if (!cpu) throw fail(404, "CPUが見つかりません。");
        remove(room, cpu);
      }
      break;
    case "profile": {
      const details = profile(body);
      if (p.avatar !== details.avatar) p.avatarRev++;
      Object.assign(p, details);
      break;
    }
    case "voice":
      p.voice = body.enabled === true ? p.voice || hex(8) : null;
      p.signals = [];
      break;
    case "leave":
      p.left = true;
      p.online = false;
      p.voice = null;
      if (room.turn === p.id) act(room, p, "fold");
      if (room.phase !== "play") remove(room, p);
      chooseHost(room);
      break;
    default: throw fail(400, "操作を確認してください。");
  }
  update(room);
}

function signal(room, p, body) {
  const target = room.players.find(member => member.id === body.to && member !== p);
  if (!p.voice || !target?.voice || target.voice !== body.epoch || p.voice !== body.fromEpoch) return;
  const {description, candidate} = body;
  if (description && (description.type === "offer" || description.type === "answer") &&
      typeof description.sdp === "string" && description.sdp.length <= 24000) {
    target.signals.push({id: ++room.signalId, from: p.id, fromEpoch: p.voice, epoch: target.voice, description,
      time: Date.now()});
  } else if (candidate && typeof candidate.candidate === "string" && candidate.candidate.length <= 2048) {
    const {candidate: value, sdpMid, sdpMLineIndex, usernameFragment} = candidate;
    target.signals.push({id: ++room.signalId, from: p.id, fromEpoch: p.voice, epoch: target.voice,
      candidate: {candidate: value, sdpMid, sdpMLineIndex, usernameFragment}, time: Date.now()});
  } else return;
  if (target.signals.length > 160) target.signals.shift();
  for (const wake of room.waiters) wake();
}

const server = createServer(async (req, res) => {
  res.setHeader("Cache-Control", "no-store");
  res.setHeader("Referrer-Policy", "no-referrer");
  res.setHeader("X-Content-Type-Options", "nosniff");
  res.setHeader("Permissions-Policy", "microphone=(self), camera=(), geolocation=()");
  try {
    const url = new URL(req.url, "http://localhost");
    const path = url.pathname;
    const inline = path === "/practice.html" ? " 'unsafe-inline'" : "";
    res.setHeader("Content-Security-Policy", "default-src 'self'; img-src 'self' blob: data:; media-src 'self' blob:; style-src 'self'" +
      inline + "; script-src 'self'" + inline + "; object-src 'none'; base-uri 'none'; frame-ancestors 'none'");
    if (req.method === "GET" && assets.has(path)) return send(res, 200, assets.get(path), staticTypes[path]);
    if (req.method === "GET" && path === "/health") return send(res, 200, {ok: true});
    if (req.method === "POST" && path === "/api/rooms") {
      const details = profile(await payload(req));
      if (rooms.size >= 300) throw fail(503, "混み合っています。時間をおいてお試しください。");
      let code;
      do { code = hex(5).toUpperCase(); } while (rooms.has(code));
      const room = {code, players: [], host: null, events: [], eventId: 0, rev: 0, signalId: 0, move: 0,
        phase: "lobby", touched: Date.now(), waiters: new Set(), dealer: -1, hand: 0, street: 0,
        turn: null, deadline: 0, board: [], result: []};
      const p = addPlayer(room, details);
      rooms.set(code, room);
      return send(res, 201, {token: p.token, state: view(room, p)});
    }
    const match = /^\/api\/rooms\/([0-9A-Fa-f]{10})\/(join|state|command|signal|avatar|ice)$/.exec(path);
    if (!match) throw fail(404, "ページが見つかりません。");
    const room = rooms.get(match[1].toUpperCase());
    if (!room) throw fail(404, "ルームが終了したか、ルームコードが違います。");
    const endpoint = match[2];
    if (req.method === "POST" && endpoint === "join") {
      const details = profile(await payload(req));
      if (room.phase !== "play") for (const p of [...room.players]) if (p.left) remove(room, p);
      const p = addPlayer(room, details);
      chooseHost(room);
      room.touched = Date.now();
      update(room);
      return send(res, 201, {token: p.token, state: view(room, p)});
    }
    const p = authenticate(req, room);
    if (!p) throw fail(401, "この端末の参加情報が無効です。入り直してください。");
    online(room, p);
    if (req.method === "GET" && endpoint === "avatar") {
      const member = room.players.find(member => member.id === url.searchParams.get("id"));
      if (!member?.avatar) throw fail(404, "写真が見つかりません。");
      return send(res, 200, Buffer.from(member.avatar.split(",")[1], "base64"), "image/jpeg");
    }
    if (req.method === "GET" && endpoint === "ice") return send(res, 200, {iceServers});
    if (req.method === "GET" && endpoint === "state") {
      const after = Number(url.searchParams.get("after"));
      p.signals = p.signals.filter(s => s.id > after && Date.now() - s.time < 60000);
      const rev = Number(url.searchParams.get("rev"));
      if (rev === room.rev && !p.signals.length && room.waiters.size < 18) await wait(room, res);
      return send(res, 200, {state: room.rev === rev ? null : view(room, p), signals: p.signals});
    }
    if (req.method === "POST" && (endpoint === "command" || endpoint === "signal")) {
      const body = await payload(req);
      if (p.left) throw fail(401, "ルームに入り直してください。");
      if (endpoint === "command") handleCommand(room, p, body);
      else signal(room, p, body);
      return send(res, 200, endpoint === "command" ? {state: view(room, p)} : {ok: true});
    }
    throw fail(404, "ページが見つかりません。");
  } catch (error) {
    if (!error.status) console.error(error);
    if (!res.headersSent) send(res, error.status || 500, {error: error.status ? error.message : "サーバーでエラーが発生しました。"});
  }
});

setInterval(() => {
  const now = Date.now();
  for (const [code, room] of rooms) {
    if (now - room.touched > 3600000) {
      rooms.delete(code);
      for (const wake of room.waiters) wake();
      continue;
    }
    let changed = false;
    for (const p of room.players) {
      if (!p.cpu && p.online && now - p.lastSeen > 35000) {
        p.online = false;
        p.voice = null;
        p.signals = [];
        changed = true;
      }
    }
    if (room.phase !== "play") {
      for (const p of [...room.players]) {
        if (p.left || (!p.cpu && now - p.lastSeen > 300000)) {
          remove(room, p);
          changed = true;
        }
      }
    }
    if (room.phase === "play" && room.deadline <= now) {
      const p = room.players.find(p => p.id === room.turn);
      if (p.cpu) cpuMove(room, p);
      else {
        if (!p.left) event(room, "timeout", p.name + "　時間切れ");
        act(room, p, p.left || limits(room, p).due ? "fold" : "call");
      }
      changed = true;
    }
    if (changed) {
      chooseHost(room);
      update(room);
    }
  }
}, 250).unref();

server.listen(port, process.env.HOST || "0.0.0.0", () => console.log("River Room listening on " + server.address().port));
