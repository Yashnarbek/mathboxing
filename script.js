/* =====================================================================
   Math Boxing 3D — sonlar nazariyasi boʻyicha ikki kishilik boks jangi
   - 3D sahna: Three.js (ring, arqonlar, projektorlar, tomoshabinlar)
   - Bokschilar: real odam avatari (yuz, soch, teri) + qoʻlqoplar;
     yurish va quvonish — studiyada yozib olingan harakatlar (mocap),
     zarbalar, himoya, nokaut — skelet orqali (IK, protsedural)
   - Savollar: 4 mavzu × 3 daraja, har biri ikki bosqichli tekshiruvdan oʻtadi
   ===================================================================== */
import * as THREE from 'three';
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { clone as cloneSkinned } from 'three/addons/utils/SkeletonUtils.js';
import { RoomEnvironment } from 'three/addons/environments/RoomEnvironment.js';
import { mergeGeometries } from 'three/addons/utils/BufferGeometryUtils.js';

/* =====================================================================
   1. Yordamchi funksiyalar
   ===================================================================== */
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const lerp = (a, b, t) => a + (b - a) * t;
const smooth = (a, b, x) => { const t = clamp((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); };
const easeOut = t => 1 - Math.pow(1 - clamp(t, 0, 1), 3);
const easeIn = t => Math.pow(clamp(t, 0, 1), 2);
const easeInOut = t => { t = clamp(t, 0, 1); return t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2; };
const rand = (a, b) => a + Math.random() * (b - a);
const pick = arr => arr[Math.floor(Math.random() * arr.length)];
const V = (x = 0, y = 0, z = 0) => new THREE.Vector3(x, y, z);
const lerpAngle = (a, b, t) => { let d = (b - a) % (Math.PI * 2); if (d > Math.PI) d -= Math.PI * 2; if (d < -Math.PI) d += Math.PI * 2; return a + d * t; };

/* =====================================================================
   2. Savollar generatori (sonlar nazariyasi)
   ===================================================================== */
/* =====================================================================
   SAVOLLAR GENERATORI — Sonlar nazariyasi (4 mavzu × 3 daraja)
   Har bir savol eʼlon qilinishidan oldin ikki bosqichli tekshiruvdan oʻtadi:
     1-bosqich: javob ikkinchi, mustaqil usul bilan qayta hisoblanadi
                (masalan, formula ↔ bittalab sanash, davriylik ↔ BigInt darajaga koʻtarish);
     2-bosqich: savol toʻgʻriligi — javob bitta butun son, 0…999999 oraligʻida,
                shartlar yagona yechimga ega, shu oʻyinda takrorlanmagan.
   Tekshiruvdan oʻtmagan savol tashlab yuboriladi va yangisi tuziladi.
   ===================================================================== */
const QB = (() => {
  /* ---------- yordamchi matematika ---------- */
  const ri = (a, b) => a + Math.floor(Math.random() * (b - a + 1));
  const pick = arr => arr[Math.floor(Math.random() * arr.length)];
  const shuffle = arr => { for (let i = arr.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [arr[i], arr[j]] = [arr[j], arr[i]]; } return arr; };
  const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a; };
  const lcm = (a, b) => a / gcd(a, b) * b;
  const gcdN = arr => arr.reduce(gcd);
  const lcmN = arr => arr.reduce(lcm);
  // tekshiruv uchun "toʻgʻridan-toʻgʻri" (sekin, lekin boshqa yoʻl bilan) usullar
  const gcdB = (...a) => { for (let d = Math.min(...a); d >= 1; d--) if (a.every(x => x % d === 0)) return d; return 1; };
  const lcmB = (...a) => { const m = Math.max(...a); for (let k = m; ; k += m) if (a.every(x => k % x === 0)) return k; };
  const isPrimeTD = n => { if (n < 2) return false; if (n % 2 === 0) return n === 2; for (let d = 3; d * d <= n; d += 2) if (n % d === 0) return false; return true; };
  const SN = 200000, SIEVE = new Uint8Array(SN + 1).fill(1);
  SIEVE[0] = SIEVE[1] = 0;
  for (let i = 2; i * i <= SN; i++) if (SIEVE[i]) for (let j = i * i; j <= SN; j += i) SIEVE[j] = 0;
  const isPrime = n => (n <= SN ? SIEVE[n] === 1 : isPrimeTD(n));
  const PR = []; for (let i = 2; i <= 3000; i++) if (SIEVE[i]) PR.push(i);
  const factor = n => { const f = []; for (let p = 2; p * p <= n; p++) if (n % p === 0) { let e = 0; while (n % p === 0) { n /= p; e++; } f.push([p, e]); } if (n > 1) f.push([n, 1]); return f; };
  const dCnt = n => factor(n).reduce((a, [, e]) => a * (e + 1), 1);
  const sigma = n => factor(n).reduce((a, [p, e]) => a * (p ** (e + 1) - 1) / (p - 1), 1);
  const phi = n => factor(n).reduce((a, [p, e]) => a * (p - 1) * p ** (e - 1), 1);
  const divsB = n => { const r = []; for (let d = 1; d * d <= n; d++) if (n % d === 0) { r.push(d); if (d * d !== n) r.push(n / d); } return r.sort((x, y) => x - y); };
  const primeDivsB = n => divsB(n).filter(isPrimeTD);
  const range = (a, b) => { const r = []; for (let i = a; i <= b; i++) r.push(i); return r; };
  const countB = (a, b, f) => { let c = 0; for (let i = a; i <= b; i++) if (f(i)) c++; return c; };
  const sumB = (a, b, f) => { let s = 0; for (let i = a; i <= b; i++) if (f(i)) s += i; return s; };
  // daraja qoldigʻi: asosiy usul — qoldiqlar davriyligi; tekshiruv — BigInt tez darajaga koʻtarish
  function powModCycle(a, e, m) {
    e = BigInt(e); if (e === 0n) return 1 % m;
    const seen = new Map(), seq = []; let x = a % m, k = 1;
    while (!seen.has(x)) { seen.set(x, k); seq.push(x); x = x * (a % m) % m; k++; }
    const start = seen.get(x), per = k - start;
    if (e < BigInt(start)) return seq[Number(e) - 1];
    return seq[start - 1 + Number((e - BigInt(start)) % BigInt(per))];
  }
  function powModBig(a, e, m) { a = BigInt(a) % BigInt(m); e = BigInt(e); m = BigInt(m); let r = 1n % m; while (e > 0n) { if (e & 1n) r = r * a % m; a = a * a % m; e >>= 1n; } return Number(r); }
  const last = (a, e) => powModCycle(a % 10, e, 10);
  const lastB = (a, e) => powModBig(a, e, 10);
  const factB = n => { let r = 1n; for (let i = 2n; i <= BigInt(n); i++) r *= i; return r; };
  // boʻlinish belgilari (javobni hisoblashdan mustaqil tekshiruv)
  function ruleDiv(s, m) {
    s = String(s);
    const tail = k => Number(s.slice(-k)), ds = [...s].reduce((a, c) => a + +c, 0);
    const alt = () => { let t = 0; [...s].reverse().forEach((c, i) => { t += i % 2 ? -c : +c; }); return t % 11 === 0; };
    const both = (x, y) => ruleDiv(s, x) && ruleDiv(s, y);
    switch (m) {
      case 2: return tail(1) % 2 === 0; case 3: return ds % 3 === 0; case 4: return tail(2) % 4 === 0;
      case 5: return tail(1) % 5 === 0; case 6: return both(2, 3); case 8: return tail(3) % 8 === 0;
      case 9: return ds % 9 === 0; case 10: return tail(1) === 0; case 11: return alt(); case 25: return tail(2) % 25 === 0;
      case 12: return both(3, 4); case 15: return both(3, 5); case 18: return both(2, 9); case 20: return both(4, 5);
      case 24: return both(3, 8); case 36: return both(4, 9); case 44: return both(4, 11); case 45: return both(5, 9);
      case 55: return both(5, 11); case 66: return both(6, 11); case 72: return both(8, 9); case 99: return both(9, 11);
      default: { let r = 0; for (const c of s) r = (r * 10 + +c) % m; return r === 0; }
    }
  }
  /* ---------- koʻrinish ---------- */
  const P = (b, e) => `${b}<sup>${e}</sup>`;
  const X = v => `<i>${v}</i>`;
  const E = (...a) => `EKUB(${a.join('; ')})`;
  const K = (...a) => `EKUK(${a.join('; ')})`;
  const list = a => a.join(', ');
  const show = (pat, v) => pat.replace(/[a-z]/g, c => X(c));
  const fill = (pat, map) => pat.replace(/[a-z]/g, c => map[c]);
  const q = (text, ans, check, key, valid) => ({ text, ans, check, key, valid });
  const NOQ = null;

  /* =================================================================
     1-MAVZU. Tub va murakkab sonlar. Boʻlinish belgilari
     ================================================================= */
  // raqam oʻrnida harf: pattern masalan "239a", "54a47"
  function digitTask(pat, m, mode, story) {
    const vars = [...new Set(pat.match(/[a-z]/g))];
    const sols = [];
    const cand = vars.length === 1 ? range(0, 9).map(d => ({ [vars[0]]: d })) : range(0, 9).flatMap(a => range(0, 9).map(b => ({ [vars[0]]: a, [vars[1]]: b })));
    for (const c of cand) { const s = fill(pat, c); if (s[0] === '0') continue; if (Number(s) % m === 0) sols.push(c); }
    const v = vars[0];
    const head = story || `${show(pat)} soni ${m} ga qoldiqsiz boʻlinishi uchun`;
    let text, ans;
    if (vars.length === 1) {
      if (!sols.length) return NOQ;
      if (mode === 'one') { if (sols.length !== 1) return NOQ; text = `${head} ${X(v)} ni toping.`; ans = sols[0][v]; }
      else if (mode === 'min') { text = `${head} ${X(v)} ning eng kichik qiymatini toping.`; ans = Math.min(...sols.map(s => s[v])); }
      else if (mode === 'max') { text = `${head} ${X(v)} ning eng katta qiymatini toping.`; ans = Math.max(...sols.map(s => s[v])); }
      else { text = `${head} ${X(v)} oʻrniga nechta turli raqam yozish mumkin?`; ans = sols.length; }
    } else {
      if (!sols.length) return NOQ;
      if (mode === 'count') { text = `${head} (${X(vars[0])}; ${X(vars[1])}) raqam juftliklari nechta?`; ans = sols.length; }
      else { text = `${head} ${X(vars[0])} + ${X(vars[1])} ning eng katta qiymatini toping.`; ans = Math.max(...sols.map(s => s[vars[0]] + s[vars[1]])); }
    }
    const check = () => {
      const ok = cand.filter(c => { const s = fill(pat, c); return s[0] !== '0' && ruleDiv(s, m); });
      if (vars.length === 1) {
        const vals = ok.map(c => c[v]);
        return mode === 'one' ? (vals.length === 1 ? vals[0] : -1) : mode === 'min' ? Math.min(...vals) : mode === 'max' ? Math.max(...vals) : vals.length;
      }
      return mode === 'count' ? ok.length : Math.max(...ok.map(c => c[vars[0]] + c[vars[1]]));
    };
    return q(text, ans, check, `dig|${pat}|${m}|${mode}`);
  }
  const randPat = (len, vars = 'a', pos) => {
    const d = range(1, len).map((_, i) => String(i === 0 ? ri(1, 9) : ri(0, 9)));
    const ps = pos || [ri(1, len - 1)];
    [...vars].forEach((v, i) => { d[ps[i]] = v; });
    return d.join('');
  };
  const T1 = {
    C: [
      () => { // oraliqdagi eng katta/kichik tub son
        const lo = ri(1, 9) * 10, hi = lo + ri(10, 30), big = Math.random() < 0.5;
        const ps = range(lo, hi).filter(isPrime); if (!ps.length) return NOQ;
        const ans = big ? ps[ps.length - 1] : ps[0];
        return q(`${lo} dan ${hi} gacha boʻlgan eng ${big ? 'katta' : 'kichik'} tub sonni toping.`, ans,
          () => { const t = range(lo, hi).filter(isPrimeTD); return big ? t[t.length - 1] : t[0]; }, `t1c1|${lo}|${hi}|${big}`);
      },
      () => { const N = ri(10, 60); return q(`1 dan ${N} gacha nechta tub son bor?`, range(1, N).filter(isPrime).length, () => countB(1, N, isPrimeTD), `t1c2|${N}`); },
      () => { // roʻyxatdagi tub sonlar soni
        const nums = shuffle([...new Set(range(1, 8).map(() => ri(2, 150)))]).slice(0, 6);
        if (nums.length < 6) return NOQ;
        const ans = nums.filter(isPrime).length;
        return q(`Quyidagi sonlardan nechtasi tub: ${list(nums)}?`, ans, () => nums.filter(isPrimeTD).length, `t1c3|${nums}`);
      },
      () => { // bitta tub son
        const p = pick(PR.filter(x => x > 10 && x < 130));
        const comp = shuffle(range(10, 130).filter(x => !isPrime(x))).slice(0, 2);
        const nums = shuffle([p, ...comp]);
        return q(`Quyidagi sonlar orasidan tub sonni toping: ${list(nums)}.`, p,
          () => { const t = nums.filter(isPrimeTD); return t.length === 1 ? t[0] : -1; }, `t1c4|${nums}`);
      },
      () => digitTask(randPat(ri(3, 4)) .replace(/.$/, 'a'), pick([2, 3, 4, 5, 9, 10]), pick(['min', 'max', 'count'])),
      () => digitTask(randPat(ri(3, 4)), pick([3, 9]), pick(['min', 'max', 'count'])),
      () => { // roʻyxatdagi sonlardan nechtasi m ga boʻlinadi
        const m = pick([2, 3, 4, 5, 6, 8, 9, 10, 11, 25]);
        const nums = range(1, 6).map(() => ri(1000, 99999));
        // kamida bittasi boʻlinsin
        nums[ri(0, 5)] = ri(100, 9999) * m;
        return q(`Quyidagi sonlardan nechtasi ${m} ga qoldiqsiz boʻlinadi: ${list(nums)}?`, nums.filter(n => n % m === 0).length,
          () => nums.filter(n => ruleDiv(n, m)).length, `t1c7|${nums}|${m}`);
      },
      () => { // k xonali eng kichik/katta karrali
        const k = pick([2, 3]), pair = pick([[2, 5], [3, 4], [2, 3], [4, 5], [3, 5], [7], [11], [13], [6], [9]]);
        const l = lcmN(pair), small = Math.random() < 0.5, lo = 10 ** (k - 1), hi = 10 ** k - 1;
        const ans = small ? Math.ceil(lo / l) * l : Math.floor(hi / l) * l;
        if (ans < lo || ans > hi) return NOQ;
        const name = k === 2 ? 'ikki' : 'uch', cond = pair.length > 1 ? `${pair.join(' va ')} ga` : `${pair[0]} ga`;
        return q(`${cond} qoldiqsiz boʻlinadigan eng ${small ? 'kichik' : 'katta'} ${name} xonali sonni toping.`, ans,
          () => { const t = range(lo, hi).filter(x => pair.every(p => x % p === 0)); return small ? t[0] : t[t.length - 1]; }, `t1c8|${k}|${pair}|${small}`);
      },
      () => { // tub koʻpaytuvchilar
        const n = ri(20, 400), f = factor(n); if (f.length < 2) return NOQ;
        const mode = pick(['max', 'cnt', 'exp2']);
        if (mode === 'exp2' && n % 2) return NOQ;
        const ans = mode === 'max' ? f[f.length - 1][0] : mode === 'cnt' ? f.reduce((a, [, e]) => a + e, 0) : f[0][1];
        const text = mode === 'max' ? `${n} sonining eng katta tub koʻpaytuvchisini toping.`
          : mode === 'cnt' ? `${n} sonini tub koʻpaytuvchilarga ajratganda nechta tub koʻpaytuvchi hosil boʻladi (takrorlanishi bilan)?`
            : `${n} sonini tub koʻpaytuvchilarga ajratib, kanonik shaklda yozing. 2 ning daraja koʻrsatkichi nechaga teng?`;
        const check = () => { let m = n, c = 0, e2 = 0, mx = 0; for (let d = 2; m > 1; d++) while (m % d === 0) { m /= d; c++; if (d === 2) e2++; mx = d; } return mode === 'max' ? mx : mode === 'cnt' ? c : e2; };
        return q(text, ans, check, `t1c9|${n}|${mode}`);
      },
      () => { const k = ri(1, 4), ps = PR.slice(0, k), ans = PR[k];
        return q(`Eratosfen gʻalvirida ${ps.join(', ').replace(/, (\d+)$/, ' va $1')} ning karralari oʻchirilgach, keyingi belgilanadigan tub sonni yozing.`, ans,
          () => { for (let x = ps[ps.length - 1] + 1; ; x++) if (ps.every(p => x % p) && isPrimeTD(x)) return x; }, `t1c10|${k}`); }
    ],
    B: [
      () => { // kanonik shakl
        const n = ri(300, 6000), f = factor(n); if (f.length < 2 || f.every(([, e]) => e < 2) || f[f.length - 1][0] > 97) return NOQ;
        const mode = pick(['max', 'expsum', 'cnt', 'exp']); const [pp, pe] = pick(f);
        const ans = mode === 'max' ? f[f.length - 1][0] : mode === 'expsum' ? f.reduce((a, [, e]) => a + e, 0) : mode === 'cnt' ? f.length : pe;
        const text = mode === 'max' ? `${n} sonining eng katta tub koʻpaytuvchisini toping.`
          : mode === 'expsum' ? `${n} sonini tub koʻpaytuvchilarga ajratib, kanonik shaklda yozing. Daraja koʻrsatkichlari yigʻindisini toping.`
            : mode === 'cnt' ? `${n} sonining kanonik yoyilmasida nechta turli tub son qatnashadi?`
              : `${n} sonini kanonik shaklda yozing. ${pp} ning daraja koʻrsatkichi nechaga teng?`;
        const check = () => { const pd = primeDivsB(n), ex = p => { let m = n, e = 0; while (m % p === 0) { m /= p; e++; } return e; };
          return mode === 'max' ? pd[pd.length - 1] : mode === 'expsum' ? pd.reduce((a, p) => a + ex(p), 0) : mode === 'cnt' ? pd.length : ex(pp); };
        return q(text, ans, check, `t1b1|${n}|${mode}|${pp}`);
      },
      () => { // oraliqdagi tub sonlar
        const a = ri(5, 70), b = a + ri(15, 40), closed = Math.random() < 0.5;
        const lo = closed ? a : a + 1, hi = closed ? b : b - 1;
        return q(closed ? `[${a}; ${b}] kesmada nechta tub son mavjud?` : `(${a}; ${b}) oraliqda nechta tub son mavjud?`,
          range(lo, hi).filter(isPrime).length, () => countB(a, b, x => (closed || (x > a && x < b)) && isPrimeTD(x)), `t1b2|${a}|${b}|${closed}`);
      },
      () => { const N = ri(30, 400); const ans = PR.filter(p => p * p <= N).pop();
        return q(`Eratosfen gʻalviri yordamida ${N} gacha boʻlgan tub sonlarni aniqlash uchun eng katta qaysi tub sonning karralarini oʻchirish yetarli?`, ans,
          () => { let best = 0; for (let p = 2; p * p <= N; p++) if (isPrimeTD(p)) best = p; return best; }, `t1b3|${N}`); },
      () => { // sanash
        const N = pick([100, 120, 150, 200, 300, 500, 1000]), [a, b] = shuffle([2, 3, 4, 5, 6, 7, 8, 9, 10, 12]).slice(0, 2);
        const mode = pick(['a', 'anb', 'aob', '3d']);
        let text, ans, f;
        if (mode === 'a') { text = `1 dan ${N} gacha ${a} ga qoldiqsiz boʻlinadigan natural sonlar nechta?`; ans = Math.floor(N / a); f = x => x % a === 0; }
        else if (mode === 'anb') { text = `1 dan ${N} gacha ${a} ga boʻlinib, ${b} ga boʻlinmaydigan natural sonlar nechta?`; ans = Math.floor(N / a) - Math.floor(N / lcm(a, b)); f = x => x % a === 0 && x % b !== 0; }
        else if (mode === 'aob') { text = `1 dan ${N} gacha ${a} yoki ${b} ga qoldiqsiz boʻlinadigan natural sonlar nechta?`; ans = Math.floor(N / a) + Math.floor(N / b) - Math.floor(N / lcm(a, b)); f = x => x % a === 0 || x % b === 0; }
        else { const m = ri(7, 25); text = `Uch xonali sonlardan nechtasi ${m} ga qoldiqsiz boʻlinadi?`; ans = Math.floor(999 / m) - Math.floor(99 / m);
          return q(text, ans, () => countB(100, 999, x => x % m === 0), `t1b4|3d|${m}`); }
        return q(text, ans, () => countB(1, N, f), `t1b4|${N}|${a}|${b}|${mode}`);
      },
      () => { const m = pick([6, 8, 11, 12, 15, 4, 9]); const len = ri(3, 5);
        return digitTask(randPat(len, 'x', [ri(1, len - 1)]), m, pick(['min', 'max', 'count', 'one'])); },
      () => { // kod: oraliqda yagona son
        const pair = pick([[3, 5, 9], [8, 9], [8, 5], [6, 5], [4, 9], [12, 15], [6, 9], [4, 7]]), l = lcmN(pair);
        const t = ri(Math.ceil(150 / l), Math.floor(2000 / l)), x = t * l, lo = x - ri(1, l - 1), hi = x + ri(1, l - 1);
        const story = pick([`Shlagbaumni ochuvchi kod ${lo} dan katta, ${hi} dan kichik. U ${pair.join(', ')} ga qoldiqsiz boʻlinadi. Kodni toping.`,
          `Muzey chiptasining raqami ${lo} dan katta, ${hi} dan kichik. Raqam ${pair.join(', ')} ga qoldiqsiz boʻlinadi. Chipta raqamini toping.`,
          `Mahsulotlar soni ${lo} dan katta va ${hi} dan kichik. Ularni ${pair.join(' tadan, ')} tadan qoldiqsiz guruhlash mumkin. Mahsulotlar sonini toping.`]);
        return q(story.replace(/, (\d+) ga/, ' va $1 ga'), x, () => { const r = range(lo + 1, hi - 1).filter(v => pair.every(p => v % p === 0)); return r.length === 1 ? r[0] : -1; }, `t1b6|${lo}|${hi}|${pair}`);
      },
      () => { // k xonali eng kichik/katta (bir nechta shart)
        const pair = pick([[7, 11], [12, 25], [8, 9, 5], [4, 7, 9], [6, 25], [9, 11]]), l = lcmN(pair), k = 4, small = Math.random() < 0.5;
        const ans = small ? Math.ceil(1000 / l) * l : Math.floor(9999 / l) * l;
        return q(`${pair.join(', ').replace(/, (\d+)$/, ' va $1')} ga qoldiqsiz boʻlinadigan eng ${small ? 'kichik' : 'katta'} toʻrt xonali sonni toping.`, ans,
          () => { const r = range(1000, 9999).filter(v => pair.every(p => v % p === 0)); return small ? r[0] : r[r.length - 1]; }, `t1b7|${pair}|${small}`);
      },
      () => { // tub sonlar juftligi
        const mode = pick(['sum', 'rect', 'prod']);
        if (mode === 'sum') { const S = pick(PR.filter(p => p > 7 && p < 120)) + 2; // S−2 tub ⇒ juftlik (2, S−2) yagona
          return q(`x + y = ${S} tenglikni qanoatlantiruvchi tub ${X('x')} va ${X('y')} sonlar uchun ${X('x')}·${X('y')} koʻpaytmani toping.`, 2 * (S - 2),
            () => { const r = []; for (let x = 2; x <= S / 2; x++) if (isPrimeTD(x) && isPrimeTD(S - x)) r.push(x * (S - x)); return r.length === 1 ? r[0] : -1; }, `t1b8|s|${S}`); }
        const [a, b] = shuffle(PR.filter(p => p < 40)).slice(0, 2), A = a * b;
        if (mode === 'rect') return q(`Toʻgʻri toʻrtburchakning boʻyi va eni tub sonlar. Uning yuzi ${A} ga teng. Perimetrini toping.`, 2 * (a + b),
          () => { const r = divsB(A).filter(d => d * d <= A && isPrimeTD(d) && isPrimeTD(A / d)); return r.length === 1 ? 2 * (r[0] + A / r[0]) : -1; }, `t1b8|r|${A}`);
        return q(`${X('x')}·${X('y')} = ${A} tenglikni qanoatlantiruvchi tub ${X('x')} va ${X('y')} sonlarning yigʻindisini toping.`, a + b,
          () => { const r = divsB(A).filter(d => d * d <= A && isPrimeTD(d) && isPrimeTD(A / d)); return r.length === 1 ? r[0] + A / r[0] : -1; }, `t1b8|p|${A}`);
      },
      () => { // parol
        const conds = pick([[3, 4], [5, 9], [6, 9], [4, 9], [3, 8], [2, 9]]), m = lcmN(conds), len = 4, pos = ri(1, 2);
        const pat = randPat(len, 'a', [pos]);
        const story = pick(['Telefon parolining sonli qismi', 'Koʻp qavatli uyning kirish eshigi kodi', 'Liftni sozlash kodi', 'Posilkani olish kodi']);
        const shown = pat.replace('a', '<span class="blank">_</span>');
        const mode = pick(['max', 'min']);
        const sols = range(0, 9).filter(d => Number(pat.replace('a', d)) % m === 0); if (!sols.length) return NOQ;
        const ans = mode === 'max' ? Math.max(...sols) : Math.min(...sols);
        return q(`${story} ${shown} koʻrinishida. Kod ham ${conds[0]} ga, ham ${conds[1]} ga qoldiqsiz boʻlinadi. Boʻsh joyga yozilishi mumkin boʻlgan eng ${mode === 'max' ? 'katta' : 'kichik'} raqamni toping.`, ans,
          () => { const s = range(0, 9).filter(d => conds.every(c => ruleDiv(pat.replace('a', d), c))); return mode === 'max' ? Math.max(...s) : Math.min(...s); }, `t1b9|${pat}|${conds}|${mode}`);
      }
    ],
    A: [
      () => { // katta sonning kanonik yoyilmasi
        const ps = shuffle(PR.filter(p => p < 50)).slice(0, ri(3, 4)).sort((a, b) => a - b);
        let n = 1; const f = ps.map(p => { const e = p < 8 ? ri(1, 4) : ri(1, 2); n *= p ** e; return [p, e]; });
        if (n < 10000 || n > 999999) return NOQ;
        const mode = pick(['max', 'cnt', 'expsum']);
        const ans = mode === 'max' ? f[f.length - 1][0] : mode === 'cnt' ? f.length : f.reduce((a, [, e]) => a + e, 0);
        const text = mode === 'max' ? `${n} sonining eng katta tub koʻpaytuvchisini toping.` : mode === 'cnt' ? `${n} sonining nechta turli tub koʻpaytuvchisi bor?`
          : `${n} sonini tub koʻpaytuvchilarga ajratib, kanonik shaklda yozing. Daraja koʻrsatkichlari yigʻindisini toping.`;
        const check = () => { let m = n, c = 0, cnt = 0, mx = 0; for (let d = 2; d * d <= m; d++) if (m % d === 0) { cnt++; mx = d; while (m % d === 0) { m /= d; c++; } } if (m > 1) { cnt++; c++; mx = m; } return mode === 'max' ? mx : mode === 'cnt' ? cnt : c; };
        return q(text, ans, check, `t1a1|${n}|${mode}`);
      },
      () => { const mode = pick(['upto', 'range', 'twin']);
        if (mode === 'upto') { const N = ri(100, 300); return q(`Eratosfen gʻalviri yordamida ${N} dan oshmaydigan tub sonlar sonini toping.`, range(2, N).filter(isPrime).length, () => countB(1, N, isPrimeTD), `t1a2|u|${N}`); }
        const a = ri(100, 200), b = a + ri(50, 120);
        if (mode === 'range') return q(`${a} dan ${b} gacha boʻlgan tub sonlar nechta?`, range(a, b).filter(isPrime).length, () => countB(a, b, isPrimeTD), `t1a2|r|${a}|${b}`);
        return q(`${a} dan ${b} gacha boʻlgan egizak tub sonlar juftliklari (p va p + 2 ikkalasi ham shu oraliqda) nechta?`, range(a, b - 2).filter(p => isPrime(p) && isPrime(p + 2)).length,
          () => countB(a, b - 2, p => isPrimeTD(p) && isPrimeTD(p + 2)), `t1a2|t|${a}|${b}`);
      },
      () => { // qoʻshish-ayirish prinsipi
        const N = pick([100, 200, 300, 500, 1000]), mode = pick(['ab_notc', 'none3', 'aorb', 'anotb']);
        let text, ans, f;
        if (mode === 'ab_notc') { const [a, b, c] = pick([[8, 9, 5], [6, 10, 4], [4, 6, 9], [3, 4, 5], [6, 9, 4]]); text = `1 dan ${N} gacha ham ${a} ga, ham ${b} ga boʻlinib, ${c} ga boʻlinmaydigan natural sonlar nechta?`;
          const l = lcm(a, b); ans = Math.floor(N / l) - Math.floor(N / lcm(l, c)); f = x => x % a === 0 && x % b === 0 && x % c !== 0; }
        else if (mode === 'none3') { const [a, b, c] = pick([[2, 3, 5], [2, 3, 7], [3, 5, 7], [2, 5, 7]]); text = `1 dan ${N} gacha ${a}, ${b} va ${c} sonlarining hech biriga qoldiqsiz boʻlinmaydigan natural sonlar nechta?`;
          const fl = d => Math.floor(N / d); ans = N - fl(a) - fl(b) - fl(c) + fl(a * b) + fl(a * c) + fl(b * c) - fl(a * b * c); f = x => x % a && x % b && x % c; }
        else if (mode === 'aorb') { const [a, b] = pick([[11, 25], [6, 25], [4, 6], [12, 18], [7, 13], [15, 21]]); text = `1 dan ${N} gacha ${a} yoki ${b} ga qoldiqsiz boʻlinadigan natural sonlar nechta?`;
          ans = Math.floor(N / a) + Math.floor(N / b) - Math.floor(N / lcm(a, b)); f = x => x % a === 0 || x % b === 0; }
        else { const [a, b] = pick([[7, 3], [12, 18], [6, 9], [15, 10], [8, 12]]); text = `1 dan ${N} gacha ${a} ga boʻlinib, ${b} ga boʻlinmaydigan natural sonlar nechta?`;
          ans = Math.floor(N / a) - Math.floor(N / lcm(a, b)); f = x => x % a === 0 && x % b !== 0; }
        return q(text, ans, () => countB(1, N, f), `t1a3|${N}|${text}`);
      },
      () => { const m = pick([72, 36, 55, 45, 44, 99, 66, 15, 24]); const len = ri(4, 6);
        const p1 = ri(0, len - 1); let p2 = ri(1, len - 1); while (p2 === p1) p2 = ri(1, len - 1);
        const pat = randPat(len, 'xy', [Math.min(p1, p2), Math.max(p1, p2)]);
        return digitTask(pat, m, pick(['count', 'maxsum'])); },
      () => { const m = pick([72, 36, 9, 11]); const len = 4; return digitTask(randPat(len, 'x', [ri(1, 2)]), m, 'one'); },
      () => { // shartlar va raqamlar yigʻindisi bilan yagona kod
        const conds = pick([[6, 8, 9], [12, 15], [4, 9], [8, 9], [6, 5]]), l = lcmN(conds), ds = pick([9, 18, 27, 12, 15]);
        const lo = ri(1, 20) * 100, hi = lo + ri(100, 300);
        const ok = range(lo + 1, hi - 1).filter(v => v % l === 0 && [...String(v)].reduce((a, c) => a + +c, 0) === ds);
        if (ok.length !== 1) return NOQ;
        const story = pick(['Dronning nazorat nuqtasi raqami', 'Yuk partiyasining kodi', 'Server kaliti', 'Seyf kodi']);
        return q(`${story} ${lo} dan katta, ${hi} dan kichik. U ${conds.join(', ').replace(/, (\d+)$/, ' va $1')} ga qoldiqsiz boʻlinadi hamda raqamlari yigʻindisi ${ds} ga teng. Uni toping.`, ok[0],
          () => { const r = range(lo + 1, hi - 1).filter(v => conds.every(c => ruleDiv(v, c)) && [...String(v)].reduce((a, c) => a + +c, 0) === ds); return r.length === 1 ? r[0] : -1; }, `t1a6|${lo}|${conds}|${ds}`);
      },
      () => { // daraja qoldigʻi ("boʻlinadimi?" savollarining raqamli shakli)
        const a = ri(2, 60), n = ri(40, 400), c = pick([1, -1, 2, 3]), m = ri(3, 13);
        const ans = ((powModCycle(a, n, m) + c) % m + m) % m;
        return q(`${P(a, n)} ${c > 0 ? '+' : '−'} ${Math.abs(c)} sonini ${m} ga boʻlgandagi qoldiqni toping.`, ans,
          () => ((powModBig(a, n, m) + c) % m + m) % m, `t1a7|${a}|${n}|${c}|${m}`); },
      () => { // ketma-ket yozilgan sonlar
        const N = ri(20, 99), m = pick([9, 3]);
        return q(`1 dan ${N} gacha boʻlgan natural sonlar ketma-ket yonma-yon yozilib hosil qilingan 123…${N} sonini ${m} ga boʻlgandagi qoldiqni toping.`, (N * (N + 1) / 2) % m,
          () => { let s = ''; for (let i = 1; i <= N; i++) s += i; let r = 0; for (const c of s) r = (r * 10 + +c) % m; return r; }, `t1a8|${N}|${m}`); },
      () => { // palindrom
        const m = pick([25, 11, 15, 45, 9, 75]), k = pick([5, 6]);
        const pals = []; const half = Math.ceil(k / 2);
        for (let h = 10 ** (half - 1); h < 10 ** half; h++) { const s = String(h); pals.push(Number(s + [...s].reverse().join('').slice(k % 2))); }
        const ok = pals.filter(x => x % m === 0); if (!ok.length) return NOQ;
        return q(`${m} ga qoldiqsiz boʻlinadigan eng kichik ${k === 5 ? 'besh' : 'olti'} xonali palindromni toping.`, Math.min(...ok),
          () => { for (let x = Math.ceil(10 ** (k - 1) / m) * m; x < 10 ** k; x += m) { const s = String(x); if (s === [...s].reverse().join('')) return x; } return -1; }, `t1a9|${m}|${k}`); }
    ]
  };

  /* =================================================================
     2-MAVZU. EKUB va EKUK
     ================================================================= */
  const items = [['qizil', 'koʻk', 'shar'], ['olma', 'nok', 'meva'], ['ruchka', 'daftar', 'buyum'], ['qalam', 'chizgʻich', 'buyum'], ['kitob', 'jurnal', 'nashr'], ['oq', 'qora', 'kub']];
  const T2 = {
    C: [
      () => { const g = ri(2, 15), u = ri(1, 8), v = ri(1, 8); if (gcd(u, v) !== 1 || u === v) return NOQ; const a = g * u, b = g * v; if (Math.max(a, b) > 100) return NOQ;
        return q(`${E(a, b)} ni toping.`, g, () => gcdB(a, b), `e2c1|${a}|${b}`); },
      () => { const a = ri(2, 30), b = ri(2, 30); if (a === b) return NOQ; const L = lcm(a, b); if (L > 200 || L === Math.max(a, b)) return NOQ;
        return q(`${K(a, b)} ni toping.`, L, () => lcmB(a, b), `e2c2|${a}|${b}`); },
      () => { const g = ri(3, 12), u = ri(2, 7), v = ri(2, 7); if (gcd(u, v) !== 1 || u === v) return NOQ; const [c1, c2, w] = pick(items);
        const a = g * u, b = g * v;
        return q(`${a} ta ${c1} va ${b} ta ${c2} ${w}ni bir xil tarkibli guruhlarga ajratish kerak. Eng koʻp nechta guruh hosil qilish mumkin?`, g, () => gcdB(a, b), `e2c3|${a}|${b}`); },
      () => { const g = ri(3, 15), u = ri(2, 8), v = ri(2, 8); if (gcd(u, v) !== 1 || u === v) return NOQ; const a = g * u, b = g * v; if (Math.max(a, b) > 120) return NOQ;
        return q(`Uzunliklari ${a} m va ${b} m boʻlgan ikki tasma bir xil uzunlikdagi eng katta boʻlaklarga kesiladi. Har bir boʻlak necha metr boʻladi?`, g, () => gcdB(a, b), `e2c4|${a}|${b}`); },
      () => { const a = ri(3, 20), b = ri(3, 20); if (a === b || a % b === 0 || b % a === 0) return NOQ; const L = lcm(a, b); if (L > 150) return NOQ;
        const obj = pick([['chiroq', 'soniyada', 'yonadi', 'yongan', 'soniyadan'], ['qoʻngʻiroq', 'daqiqada', 'chalinadi', 'chalingan', 'daqiqadan'], ['avtobus', 'daqiqada', 'bekatdan joʻnaydi', 'joʻnagan', 'daqiqadan'], ['signal', 'soniyada', 'beriladi', 'berilgan', 'soniyadan']]);
        return q(`Bir ${obj[0]} har ${a} ${obj[1]}, ikkinchisi har ${b} ${obj[1]} ${obj[2]}. Ular hozir birga ${obj[3]} boʻlsa, yana necha ${obj[4]} keyin birga ${obj[2]}?`, L, () => lcmB(a, b), `e2c5|${a}|${b}`); },
      () => { const a = ri(4, 25), b = ri(4, 25); if (a === b || a % b === 0 || b % a === 0) return NOQ; const L = lcm(a, b); if (L > 300) return NOQ;
        return q(`${a} ga ham, ${b} ga ham qoldiqsiz boʻlinadigan eng kichik natural sonni toping.`, L, () => { for (let x = 1; ; x++) if (x % a === 0 && x % b === 0) return x; }, `e2c6|${a}|${b}`); },
      () => { const g = ri(2, 12), u = ri(2, 7), v = ri(2, 7), k = ri(2, 5); if (gcd(u, v) !== 1 || u === v) return NOQ; const a = g * u, b = g * v; if (Math.max(a, b) > 90) return NOQ;
        return q(`${a} va ${b} sonlarining eng katta umumiy boʻluvchisini toping va uni ${k} ga koʻpaytiring.`, g * k, () => gcdB(a, b) * k, `e2c7|${a}|${b}|${k}`); }
    ],
    B: [
      () => { const g = ri(2, 12), us = shuffle(range(2, 15)).slice(0, 3); if (gcdN(us) !== 1) return NOQ; const ns = us.map(u => u * g); if (Math.max(...ns) > 200) return NOQ;
        return q(`${E(...ns)} ni toping.`, g, () => gcdB(...ns), `e2b1|${ns}`); },
      () => { const ns = shuffle(range(4, 70)).slice(0, 3); const L = lcmN(ns); if (L > 3000 || L < 60) return NOQ;
        return q(`${K(...ns)} ni toping.`, L, () => lcmB(...ns), `e2b2|${ns}`); },
      () => { const g = ri(6, 120), u = ri(5, 60), v = ri(5, 60); if (gcd(u, v) !== 1 || u === v) return NOQ; const a = g * u, b = g * v; if (a < 1000 || b < 1000 || a > 9999 || b > 9999) return NOQ;
        return q(`${E(a, b)} ni toping.`, g, () => gcdB(a, b), `e2b3|${a}|${b}`); },
      () => { // koʻpaytma, EKUB, EKUK bogʻlanishi
        const g = ri(2, 12), u = ri(1, 9), v = ri(2, 9); if (gcd(u, v) !== 1 || u === v) return NOQ; const a = g * u, b = g * v, L = g * u * v, Pd = a * b;
        const mode = pick(['L', 'P', 'G']);
        if (mode === 'L') return q(`Ikki natural sonning koʻpaytmasi ${Pd}, EKUBi esa ${g} ga teng. Ularning EKUKini toping.`, L, () => Pd / gcdB(a, b), `e2b4|L|${Pd}|${g}`);
        if (mode === 'P') return q(`Ikki natural sonning EKUBi ${g}, EKUKi ${L} ga teng. Shu sonlarning koʻpaytmasini toping.`, Pd, () => gcdB(a, b) * lcmB(a, b), `e2b4|P|${g}|${L}`);
        return q(`Ikki natural sonning koʻpaytmasi ${Pd}, EKUKi ${L} ga teng. Ularning EKUBini toping.`, g, () => gcdB(a, b), `e2b4|G|${Pd}|${L}`);
      },
      () => { const [k1, k2] = pick([[3, 5], [2, 7], [4, 9], [5, 6], [3, 8], [7, 4]]), n = ri(4, 30), mode = pick(['g', 'l']);
        if (mode === 'g') { const G = n; return q(`${E(k1 + '<i>n</i>', k2 + '<i>n</i>')} = ${G} boʻlsa, ${X('n')} ni toping.`, n, () => { for (let m = 1; m <= 1000; m++) if (gcd(k1 * m, k2 * m) === G) return m; }, `e2b5|g|${k1}|${k2}|${n}`); }
        const [a1, a2] = pick([[4, 6], [6, 9], [10, 15], [8, 12], [6, 10]]), L = lcm(a1, a2) * n;
        return q(`${K(a1 + '<i>n</i>', a2 + '<i>n</i>')} = ${L} boʻlsa, ${X('n')} ni toping.`, n, () => { for (let m = 1; m <= 2000; m++) if (lcmB(a1 * m, a2 * m) === L) return m; }, `e2b5|l|${a1}|${a2}|${n}`);
      },
      () => { const mode = pick(['gmax', 'lmin', 'lmin2']);
        if (mode === 'gmax') { const a = pick([18, 24, 30, 36, 42, 60]), g = pick(divsB(a).filter(d => d > 1 && d < a)), lim = ri(g + 1, 3 * g + 6);
          const ok = range(1, lim - 1).filter(x => gcd(a, x) === g); if (!ok.length) return NOQ;
          return q(`${E(a, X('x'))} = ${g} va ${X('x')} &lt; ${lim} boʻlsa, ${X('x')} ning eng katta natural qiymatini toping.`, Math.max(...ok), () => { for (let x = lim - 1; x >= 1; x--) if (gcdB(a, x) === g) return x; }, `e2b6|g|${a}|${g}|${lim}`); }
        const a = pick([6, 8, 10, 12, 14, 15, 18, 21]), x0 = ri(2, 30), L = lcm(a, x0); if (L === a) return NOQ;
        if (mode === 'lmin') { const ok = range(1, L).filter(x => lcm(a, x) === L);
          return q(`${K(a, X('x'))} = ${L} boʻladigan eng kichik natural ${X('x')} ni toping.`, ok[0], () => { for (let x = 1; ; x++) if (lcmB(a, x) === L) return x; }, `e2b6|l|${a}|${L}`); }
        const lo = ri(5, L - 1), ok = range(lo + 1, L).filter(x => lcm(a, x) === L); if (!ok.length) return NOQ;
        return q(`${X('x')} &gt; ${lo} va ${K(X('x'), a)} = ${L} boʻlsa, ${X('x')} ning eng kichik natural qiymatini toping.`, ok[0], () => { for (let x = lo + 1; x <= L; x++) if (lcmB(a, x) === L) return x; return -1; }, `e2b6|l2|${a}|${L}|${lo}`);
      },
      () => { const [p, r] = pick([[2, 5], [3, 4], [3, 5], [2, 7], [4, 5], [5, 6]]), k = ri(2, 12), mode = pick(['sumL', 'bigG']);
        if (mode === 'sumL') { const L = p * r * k; return q(`Nisbati ${p} : ${r} boʻlgan ikkita natural sonning EKUKi ${L} ga teng. Ularning yigʻindisini toping.`, (p + r) * k,
          () => { for (let a = 1; a <= L; a++) for (const b of [a * r / p]) if (Number.isInteger(b) && lcmB(a, b) === L) return a + b; return -1; }, `e2b7|s|${p}|${r}|${L}`); }
        return q(`Nisbati ${p} : ${r} boʻlgan ikkita natural sonning EKUBi ${k} ga teng. Katta sonni toping.`, r * k,
          () => { for (let a = 1; a <= 1000; a++) { const b = a * r / p; if (Number.isInteger(b) && gcdB(a, b) === k) return b; } return -1; }, `e2b7|g|${p}|${r}|${k}`);
      },
      () => { const m = pick([15, 21, 32, 36, 18, 14, 20, 35]), a = ri(2, 20), b = a + ri(10, 30);
        return q(`[${a}; ${b}] kesmadagi natural sonlardan nechtasi ${m} bilan oʻzaro tub?`, range(a, b).filter(x => gcd(x, m) === 1).length, () => countB(a, b, x => gcdB(x, m) === 1), `e2b8|${a}|${b}|${m}`); },
      () => { const g = ri(6, 30), us = shuffle(range(2, 9)).slice(0, 3); if (gcdN(us) !== 1) return NOQ; const ns = us.map(u => u * g).sort((x, y) => x - y);
        const mode = pick(['tasma', 'shar']);
        if (mode === 'tasma') return q(`Uzunliklari ${ns.map(n => n + ' m').join(', ').replace(/, ([^,]+)$/, ' va $1')} boʻlgan uchta tasma bir xil uzunlikdagi eng katta boʻlaklarga kesiladi. Har bir boʻlak necha metr boʻladi?`, g, () => gcdB(...ns), `e2b9|t|${ns}`);
        return q(`${ns[0]} ta qizil, ${ns[1]} ta koʻk va ${ns[2]} ta yashil sharni bir xil tarkibli guruhlarga ajratish kerak. Eng koʻp nechta guruh hosil boʻladi?`, g, () => gcdB(...ns), `e2b9|s|${ns}`);
      },
      () => { const ps = shuffle([4, 5, 6, 8, 9, 10, 12, 14, 15, 18, 20, 24, 30]).slice(0, ri(2, 3)), L = lcmN(ps); if (L > 400) return NOQ;
        return q(`${ps.length === 3 ? 'Uchta' : 'Ikkita'} qoʻngʻiroq mos ravishda har ${ps.join(', ').replace(/, (\d+)$/, ' va $1')} daqiqada chalinadi. Ular hozir birga chalingan boʻlsa, yana necha daqiqadan keyin birga chalinadi?`, L, () => lcmB(...ps), `e2b10|${ps}`); },
      () => { const [a, b] = pick([[24, 36], [42, 27], [45, 60], [12, 18], [20, 30], [16, 24], [35, 21]]), L = lcm(a, b), N = pick([500, 1000, 2000]), mode = pick(['cnt', 'sum']);
        if (mode === 'cnt') return q(`${a} va ${b} sonlarining ${N} dan kichik musbat umumiy karralari nechta?`, Math.floor((N - 1) / L), () => countB(1, N - 1, x => x % a === 0 && x % b === 0), `e2b11|c|${a}|${b}|${N}`);
        const k = Math.floor(N / L); return q(`${a} va ${b} sonlarining ${N} dan oshmaydigan musbat umumiy karralari yigʻindisini toping.`, L * k * (k + 1) / 2, () => sumB(1, N, x => x % a === 0 && x % b === 0), `e2b11|s|${a}|${b}|${N}`);
      },
      () => { const [a, b] = pick([[18, 24], [16, 20], [12, 15], [10, 14], [9, 12]]), r = ri(1, Math.min(a, b) - 1), lo = pick([100, 200, 500, 1000]), L = lcm(a, b);
        const ans = Math.floor((lo - r) / L + 1) * L + r;
        return q(`${a} va ${b} ga boʻlganda ${r} qoldiq beradigan ${lo} dan katta eng kichik natural sonni toping.`, ans > lo ? ans : ans + L,
          () => { for (let x = lo + 1; ; x++) if (x % a === r && x % b === r) return x; }, `e2b12|${a}|${b}|${r}|${lo}`); }
    ],
    A: [
      () => { // EKUB va EKUK berilgan — a+b eng kichik / juftliklar soni
        const g = ri(2, 20), ps = shuffle([2, 3, 5, 7]).slice(0, ri(2, 3)); let r = 1; const f = ps.map(p => { const e = ri(1, 2); r *= p ** e; return p ** e; });
        const L = g * r; if (L > 99999) return NOQ;
        // r ning oʻzaro tub boʻlaklarga ajralishi
        const pairs = []; const k = f.length; for (let mask = 0; mask < 1 << k; mask++) { let u = 1; f.forEach((x, i) => { if (mask >> i & 1) u *= x; }); const v = r / u; if (u <= v) pairs.push([g * u, g * v]); }
        const mode = pick(['minsum', 'count']);
        if (mode === 'minsum') return q(`${E('<i>a</i>', '<i>b</i>')} = ${g}, ${K('<i>a</i>', '<i>b</i>')} = ${L} boʻlsa, <i>a</i> + <i>b</i> ning eng kichik qiymatini toping.`, Math.min(...pairs.map(([a, b]) => a + b)),
          () => { let best = Infinity; for (const a of divsB(L)) { if (a % g) continue; const b = g * L / a; if (Number.isInteger(b) && gcd(a, b) === g && lcm(a, b) === L) best = Math.min(best, a + b); } return best; }, `e2a1|m|${g}|${L}`);
        return q(`Tartib hisobga olinmasa, ${E('<i>a</i>', '<i>b</i>')} = ${g}, ${K('<i>a</i>', '<i>b</i>')} = ${L} shartlarni qanoatlantiruvchi (<i>a</i>, <i>b</i>) natural sonlar juftliklari nechta?`, pairs.length,
          () => { let c = 0; for (const a of divsB(L)) { const b = g * L / a; if (a <= b && Number.isInteger(b) && gcd(a, b) === g && lcm(a, b) === L) c++; } return c; }, `e2a1|c|${g}|${L}`);
      },
      () => { const b = pick([84, 180, 120, 72, 90, 126]), n = ri(10, 400); const g = gcd(n, b), L = lcm(n, b); if (g === 1 || g === n || L > 99999) return NOQ;
        return q(`${X('n')} natural sonini toping: ${E(X('n'), b)} = ${g}, ${K(X('n'), b)} = ${L}.`, n,
          () => { for (let m = 1; m <= L; m++) if (gcdB(m, b) === g && lcm(m, b) === L) return m; }, `e2a2|${b}|${g}|${L}`); },
      () => { const g = ri(3, 36), s = ri(5, 25), S = g * s; if (S > 400) return NOQ; const mode = pick(['cnt', 'maxprod']);
        const ks = range(1, s - 1).filter(u => u < s - u && gcd(u, s - u) === 1); if (!ks.length) return NOQ;
        if (mode === 'cnt') return q(`<i>a</i> &lt; <i>b</i> boʻlsin. <i>a</i> + <i>b</i> = ${S}, ${E('<i>a</i>', '<i>b</i>')} = ${g} shartlarni qanoatlantiruvchi (<i>a</i>, <i>b</i>) juftliklar sonini toping.`, ks.length,
          () => { let c = 0; for (let a = 1; a < S - a; a++) if (gcdB(a, S - a) === g) c++; return c; }, `e2a3|c|${S}|${g}`);
        return q(`<i>a</i> + <i>b</i> = ${S}, ${E('<i>a</i>', '<i>b</i>')} = ${g} boʻlsa, <i>a</i>·<i>b</i> koʻpaytmaning eng katta qiymatini toping.`, Math.max(...ks.map(u => g * u * g * (s - u))),
          () => { let best = -1; for (let a = 1; a < S; a++) if (gcdB(a, S - a) === g) best = Math.max(best, a * (S - a)); return best; }, `e2a3|p|${S}|${g}`);
      },
      () => { const mode = pick(['phi', 'range', 'sum']);
        if (mode === 'phi') { const N = pick([50, 60, 72, 84, 90, 100, 105, 120, 180, 210, 240, 360, 420, 840]); return q(`1 dan ${N} gacha boʻlgan natural sonlardan nechtasi ${N} bilan oʻzaro tub?`, phi(N), () => countB(1, N, x => gcdB(x, N) === 1), `e2a4|p|${N}`); }
        if (mode === 'range') { const m = pick([21, 30, 35, 42, 210, 15]), M = ri(50, 400); const per = phi(m); const ans = Math.floor(M / m) * per + range(1, M % m).filter(x => gcd(x, m) === 1).length;
          return q(`1 ≤ ${X('n')} ≤ ${M} boʻlsa, ${m} bilan oʻzaro tub boʻlgan ${X('n')} lar nechta?`, ans, () => countB(1, M, x => gcdB(x, m) === 1), `e2a4|r|${m}|${M}`); }
        const S = ri(20, 150); return q(`${X('x')} + ${X('y')} = ${S} tenglikni qanoatlantiruvchi oʻzaro tub natural ${X('x')} va ${X('y')} sonlarning tartiblangan juftliklari nechta?`, phi(S),
          () => countB(1, S - 1, x => gcdB(x, S - x) === 1), `e2a4|s|${S}`);
      },
      () => { const g = ri(2, 60), u = ri(20, 160), v = ri(20, 160); if (gcd(u, v) !== 1) return NOQ; const a = g * u, b = g * v; if (a > 9999 || b > 9999 || a < 500 || b < 500) return NOQ;
        return q(`Evklid algoritmidan foydalanib ${E(a, b)} ni toping.`, g, () => gcdB(a, b), `e2a5|${a}|${b}`); },
      () => { const a = ri(20, 150), b = ri(20, 150); const k = gcd(a, b); if (a === b || k < 2) return NOQ;
        return q(`Agar ${E(P(2, a) + ' − 1', P(2, b) + ' − 1')} = ${P(2, '<i>k</i>')} − 1 boʻlsa, ${X('k')} ni toping.`, k,
          () => { let x = 2n ** BigInt(a) - 1n, y = 2n ** BigInt(b) - 1n; while (y) { [x, y] = [y, x % y]; } return (x + 1n).toString(2).length - 1; }, `e2a6|${a}|${b}`); },
      () => { const p = ri(12, 40), r = ri(12, 45); if (p === r) return NOQ; const L = lcm(p, r); if (L > 1500) return NOQ; const T = L * ri(2, 9) + pick([0, ri(1, L - 1)]);
        const o = pick([['Ikki avtobus bekatga mos ravishda', 'daqiqada keladi', 'kelgan', 'daqiqada', 'birga keladi'], ['Ikki kuzatuv kamerasi maʼlumotlarni', 'soniyada serverga yuboradi', 'yuborgan', 'soniyada', 'birga yuboradi'], ['Ikki sugʻorish tizimi', 'daqiqada ishga tushadi', 'ishga tushgan', 'daqiqada', 'birga ishlaydi']]);
        return q(`${o[0]} har ${p} va ${r} ${o[1]}. Ular hozir birga ${o[2]} boʻlsa, keyingi ${T} ${o[3]} yana necha marta ${o[4]}?`, Math.floor(T / L),
          () => countB(1, T, t => t % p === 0 && t % r === 0), `e2a7|${p}|${r}|${T}`); },
      () => { const g = ri(4, 30), u = ri(2, 9), v = ri(2, 9); if (gcd(u, v) !== 1 || u === v) return NOQ; const a = g * u, b = g * v, L = g * u * v; if (L > 2000) return NOQ;
        const mode = pick(['period', 'cycles']);
        if (mode === 'period') return q(`Birinchi qurilma har ${a} daqiqada ishga tushadi. Ikki qurilma davrining EKUBi ${g}, EKUKi ${L}. Ikkinchi qurilmaning davrini toping.`, b,
          () => { for (let x = 1; x <= L; x++) if (gcdB(a, x) === g && lcm(a, x) === L) return x; }, `e2a8|p|${a}|${g}|${L}`);
        return q(`Birinchi qurilmaning davri ${a} soniya. Ikki qurilma davrining EKUBi ${g}, EKUKi ${L}. Ikkinchi qurilma umumiy vaqtgacha (${L} soniyagacha) nechta sikl bajaradi?`, L / b,
          () => { for (let x = 1; x <= L; x++) if (gcdB(a, x) === g && lcm(a, x) === L) return L / x; }, `e2a8|c|${a}|${g}|${L}`);
      },
      () => { const ms = pick([[2, 3, 4, 5, 6], [3, 4, 5], [2, 3, 5], [4, 6, 9], [2, 5, 7]]), r = 1, k = pick([7, 11, 13, 17]); const L = lcmN(ms);
        if (ms.includes(k)) return NOQ; let x = r; while (x % k !== 0) x += L; if (x > 999999) return NOQ;
        return q(`Natural sonni ${ms.join(', ').replace(/, (\d+)$/, ' va $1')} ga boʻlganda har safar ${r} qoldiq qoladi. Shu son ${k} ga qoldiqsiz boʻlinsa, eng kichik mumkin boʻlgan qiymatini toping.`, x,
          () => { for (let y = 2; y <= 999999; y++) if (ms.every(m => y % m === r) && y % k === 0) return y; return -1; }, `e2a9|${ms}|${k}`); },
      () => { const ms = pick([[42, 49, 56], [18, 30, 42], [12, 15, 18], [20, 30, 45]]), r = ri(1, Math.min(...ms) - 1), lo = pick([1000, 2000, 500]); const L = lcmN(ms);
        let x = Math.floor((lo - r) / L) * L + r; while (x <= lo) x += L;
        return q(`${ms.join(', ').replace(/, (\d+)$/, ' va $1')} ga boʻlganda ${r} qoldiq beradigan ${lo} dan katta eng kichik natural sonni toping.`, x,
          () => { for (let y = lo + 1; ; y++) if (ms.every(m => y % m === r)) return y; }, `e2a10|${ms}|${r}|${lo}`); }
    ]
  };

  /* =================================================================
     3-MAVZU. Sonning boʻluvchilari
     ================================================================= */
  const T3gen = (max, opts) => [
    () => { const n = ri(6, max); if (isPrime(n)) return NOQ; return q(`${n} sonining natural boʻluvchilari sonini toping.`, dCnt(n), () => divsB(n).length, `d1|${n}`); },
    () => { const n = ri(6, Math.min(max, opts.sigMax)); if (isPrime(n)) return NOQ; return q(`${n} sonining barcha natural boʻluvchilari yigʻindisini toping.`, sigma(n), () => divsB(n).reduce((a, b) => a + b, 0), `d2|${n}`); },
    () => { const n = ri(6, max); if (isPrime(n)) return NOQ; return q(`${n} sonining barcha butun boʻluvchilari sonini toping.`, 2 * dCnt(n), () => 2 * divsB(n).length, `d3|${n}`); },
    () => { const n = ri(10, max); const f = factor(n); if (f.length < 2) return NOQ; const mode = pick(['cnt', 'sum']);
      return q(`${n} sonining turli tub boʻluvchilari ${mode === 'cnt' ? 'sonini' : 'yigʻindisini'} toping.`, mode === 'cnt' ? f.length : f.reduce((a, [p]) => a + p, 0),
        () => { const p = primeDivsB(n); return mode === 'cnt' ? p.length : p.reduce((a, b) => a + b, 0); }, `d4|${n}|${mode}`); },
    () => { const g = ri(2, opts.cg), u = ri(2, 9), v = ri(2, 9); if (gcd(u, v) !== 1 || u === v) return NOQ; const a = g * u, b = g * v; if (Math.max(a, b) > max) return NOQ;
      const mode = opts.cSum && Math.random() < 0.5 ? 'sum' : 'cnt';
      return q(`${a} va ${b} sonlarining umumiy natural boʻluvchilari ${mode === 'cnt' ? 'sonini' : 'yigʻindisini'} toping.`, mode === 'cnt' ? dCnt(g) : sigma(g),
        () => { const c = divsB(a).filter(d => b % d === 0); return mode === 'cnt' ? c.length : c.reduce((x, y) => x + y, 0); }, `d5|${a}|${b}|${mode}`); }
  ];
  const T3 = {
    C: T3gen(100, { sigMax: 60, cg: 12, cSum: false }),
    B: [...T3gen(500, { sigMax: 200, cg: 30, cSum: true }),
      () => { const n = pick([12, 18, 20, 24, 30, 36, 40, 48, 50, 60, 72]); const [obj, box] = pick([['pechenye', 'paket'], ['qalam', 'quti'], ['gul', 'guldasta'], ['olma', 'savat'], ['kitob', 'javon']]);
        const mode = pick(['cnt', 'sum']);
        if (mode === 'cnt') return q(`${n} ta ${obj}ni ${box}larga teng va ortib qolmasdan joylashtirish kerak. Bitta ${box}dagi ${obj}lar soni nechta turli natural qiymat olishi mumkin?`, dCnt(n), () => divsB(n).length, `d6|c|${n}`);
        return q(`${n} ta ${obj} ${box}larga teng va ortib qolmasdan joylashtiriladi. Bitta ${box}dagi ${obj}lar soni olishi mumkin boʻlgan barcha natural qiymatlar yigʻindisini toping.`, sigma(n), () => divsB(n).reduce((a, b) => a + b, 0), `d6|s|${n}`); },
      () => { const n = ri(25, 150); return q(`1·2·3·…·${n} koʻpaytma nechta nol raqami bilan tugaydi?`, Math.floor(n / 5) + Math.floor(n / 25) + Math.floor(n / 125),
        () => { const s = factB(n).toString(); return s.length - s.replace(/0+$/, '').length; }, `d7|${n}`); }
    ],
    A: [
      () => { const ps = shuffle([2, 3, 5, 7, 11, 13]).slice(0, ri(2, 3)).sort((a, b) => a - b); let n = 1; const f = ps.map(p => { const e = ri(1, 4); n *= p ** e; return [p, e]; });
        if (n > 5e8) return NOQ; const txt = f.map(([p, e]) => e > 1 ? P(p, e) : String(p)).join(' · ');
        return q(`${txt} sonining natural boʻluvchilari sonini toping.`, f.reduce((a, [, e]) => a * (e + 1), 0 + 1), () => divsB(n).length, `d8|${n}`); },
      () => { const base = shuffle([2, 3, 5, 7, 11, 13]).slice(0, ri(2, 3)); const fixed = base.slice(0, -1).map(p => [p, ri(1, 4)]); const pm = base[base.length - 1], m = ri(1, 6);
        if (fixed.reduce((a, [p, e]) => a * p ** e, 1) * pm ** m > 1e12) return NOQ;
        const D = fixed.reduce((a, [, e]) => a * (e + 1), 1) * (m + 1); const txt = fixed.map(([p, e]) => e > 1 ? P(p, e) : String(p)).join(' · ') + ' · ' + P(pm, '<i>m</i>');
        return q(`${txt} sonining natural boʻluvchilari soni ${D} ta boʻlsa, ${X('m')} ni toping.`, m,
          () => { const cntTD = n => { let c = 1; for (let d = 2; d * d <= n; d++) { let e = 0; while (n % d === 0) { n /= d; e++; } c *= e + 1; } return n > 1 ? c * 2 : c; };
            for (let k = 1; k <= 30; k++) { let n = 1; fixed.forEach(([p, e]) => { n *= p ** e; }); n *= pm ** k; if (n > 1e15) break; if (cntTD(n) === D) return k; } return -1; }, `d9|${txt}|${D}`); },
      () => { const n = ri(200, 2000); const f = factor(n); if (f.length < 2) return NOQ;
        return q(`${n} sonini tub koʻpaytuvchilarga ajrating va uning barcha natural boʻluvchilari yigʻindisini toping.`, sigma(n), () => divsB(n).reduce((a, b) => a + b, 0), `d10|${n}`); },
      () => { const mode = pick(['prod', 'fact']);
        if (mode === 'prod') { const ns = range(1, ri(2, 3)).map(() => ri(6, 48)); const n = ns.reduce((a, b) => a * b, 1); if (n > 2e6) return NOQ;
          return q(`${ns.join(' · ')} ifodaning qiymatini hisoblang va natijaning natural boʻluvchilari sonini toping.`, dCnt(n), () => divsB(n).length, `d11|${ns}`); }
        const a = ri(6, 25), b = a - ri(1, 2); let n = 1; for (let i = b + 1; i <= a; i++) n *= i;
        return q(`<span class="fr"><span>${a}!</span><span>${b}!</span></span> ifodaning qiymatini hisoblang va natijaning natural boʻluvchilari sonini toping.`, dCnt(n),
          () => divsB(Number(factB(a) / factB(b))).length, `d11f|${a}|${b}`); },
      () => { const g = ri(6, 60), u = ri(2, 9), v = ri(2, 9); if (gcd(u, v) !== 1 || u === v) return NOQ; const a = g * u, b = g * v; if (Math.max(a, b) > 600) return NOQ; const mode = pick(['cnt', 'sum']);
        return q(`${a} va ${b} sonlarining barcha umumiy natural boʻluvchilari ${mode === 'cnt' ? 'sonini' : 'yigʻindisini'} toping.`, mode === 'cnt' ? dCnt(g) : sigma(g),
          () => { const c = divsB(a).filter(d => b % d === 0); return mode === 'cnt' ? c.length : c.reduce((x, y) => x + y, 0); }, `d12|${a}|${b}|${mode}`); },
      () => { const k = pick([6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24]); let ans = 1; while (dCnt(ans) !== k) ans++;
        return q(`Natural boʻluvchilari soni ${k} ta boʻlgan eng kichik natural sonni toping.`, ans, () => { for (let n = 1; ; n++) if (divsB(n).length === k) return n; }, `d13|${k}`); },
      () => { const n = ri(100, 1000); return q(`1·2·3·…·${n} koʻpaytma nechta nol raqami bilan tugaydi?`, Math.floor(n / 5) + Math.floor(n / 25) + Math.floor(n / 125) + Math.floor(n / 625),
        () => { const s = factB(n).toString(); return s.length - s.replace(/0+$/, '').length; }, `d14|${n}`); },
      () => { const n = ri(60, 1000); const f = factor(n); if (f.length < 2) return NOQ; const mode = pick(['diff', 'prod']);
        return q(mode === 'diff' ? `${n} sonining eng katta va eng kichik tub boʻluvchilari ayirmasini toping.` : `${n} sonining barcha turli tub boʻluvchilari koʻpaytmasini toping.`,
          mode === 'diff' ? f[f.length - 1][0] - f[0][0] : f.reduce((a, [p]) => a * p, 1),
          () => { const p = primeDivsB(n); return mode === 'diff' ? p[p.length - 1] - p[0] : p.reduce((a, b) => a * b, 1); }, `d15|${n}|${mode}`); },
      () => { const n = pick([24, 36, 48, 64, 72, 90, 96, 100, 120, 144, 180, 216]); const story = pick([`Robot ${n} sonining har bir musbat va manfiy butun boʻluvchisi uchun alohida sinovdan oʻtadi. Jami nechta sinov bajariladi?`,
        `Dron boshqaruv tizimida ${n} sonining barcha musbat va manfiy butun boʻluvchilari alohida buyruq hisoblanadi. Buyruqlar sonini toping.`]);
        return q(story, 2 * dCnt(n), () => 2 * divsB(n).length, `d16|${n}`); },
      () => { const g = ri(4, 24), u = ri(2, 6), v = ri(2, 6); if (gcd(u, v) !== 1 || u === v) return NOQ; const a = g * u, b = g * v; const mode = pick(['cnt', 'sum']);
        const ctx = pick([['Dasturchi', 'GB hajmli ikki xotira modulini bir xil hajmdagi butun gigabaytli bloklarga boʻlmoqchi', 'Blok hajmini'], ['Logistika kompaniyasi', 'tonna yukni bir xil sigʻimli yuk mashinalariga toʻliq ortmoqchi', 'Mashina sigʻimini'], ['Kafe', 'litr sharbatni bir xil hajmdagi idishlarga toʻliq taqsimlamoqchi', 'Idish hajmini']]);
        if (mode === 'cnt') return q(`${ctx[0]} ${a} va ${b} ${ctx[1]}. ${ctx[2]} necha xil natural qiymatda tanlash mumkin?`, dCnt(g), () => divsB(a).filter(d => b % d === 0).length, `d17|c|${a}|${b}`);
        return q(`${ctx[0]} ${a} va ${b} ${ctx[1]}. Mumkin boʻlgan barcha qiymatlar yigʻindisini toping.`, sigma(g), () => divsB(a).filter(d => b % d === 0).reduce((x, y) => x + y, 0), `d17|s|${a}|${b}`); }
    ]
  };

  /* =================================================================
     4-MAVZU. Oxirgi raqam
     ================================================================= */
  const mod10 = x => ((x % 10) + 10) % 10;
  const dull = x => [0, 1, 5, 6].includes(x % 10); // oxirgi raqami doim oʻzgarmaydigan asoslar
  const T4 = {
    C: [
      () => { const k = ri(2, 4), ns = range(1, k).map(() => ri(10, 500)); return q(`${ns.join(' + ')} yigʻindining oxirgi raqamini toping.`, mod10(ns.reduce((a, b) => a + b % 10, 0)), () => Number(ns.reduce((a, b) => a + BigInt(b), 0n) % 10n), `l1|${ns}`); },
      () => { const a = ri(50, 600), b = ri(10, a - 1); return q(`${a} − ${b} ayirmaning oxirgi raqamini toping.`, mod10(a % 10 - b % 10), () => Number(BigInt(a - b) % 10n), `l2|${a}|${b}`); },
      () => { const k = ri(2, 4), ns = range(1, k).map(() => ri(3, 150)); return q(`${ns.join(' · ')} koʻpaytmaning oxirgi raqamini toping.`, ns.reduce((a, b) => a * (b % 10) % 10, 1), () => Number(ns.reduce((a, b) => a * BigInt(b), 1n) % 10n), `l3|${ns}`); },
      () => { const a = ri(2, 29), e = ri(2, 15); return q(`${P(a, e)} sonining oxirgi raqamini toping.`, last(a, e), () => Number(BigInt(a) ** BigInt(e) % 10n), `l4|${a}|${e}`); },
      () => { const a = pick([5, 6, 11, 21, 25, 40, 15, 16, 26, 30, 35, 36, 50, 51]), e = ri(20, 3000); return q(`${P(a, e)} sonining oxirgi raqamini toping.`, last(a, e), () => lastB(a, e), `l5|${a}|${e}`); },
      () => { const a = range(1, 3).map(() => ri(5, 30)), b = range(1, 3).map(() => ri(5, 30)), op = pick(['+', '−']); const A = a.reduce((x, y) => x * y, 1), B = b.reduce((x, y) => x * y, 1);
        if (op === '−' && A <= B) return NOQ; const ans = mod10(a.reduce((x, y) => x * y % 10, 1) + (op === '+' ? 1 : -1) * b.reduce((x, y) => x * y % 10, 1));
        return q(`${a.join(' · ')} ${op} ${b.join(' · ')} ifodaning oxirgi raqamini toping.`, ans, () => Number(BigInt(op === '+' ? A + B : A - B) % 10n), `l6|${a}|${op}|${b}`); },
      () => { const n = ri(1, 9); return q(`${n}! sonining oxirgi raqamini toping.`, n >= 5 ? 0 : [1, 1, 2, 6, 4][n], () => Number(factB(n) % 10n), `l7|${n}`); },
      () => { const a = ri(10, 110), b = ri(10, 110), e = ri(2, 5), op = pick(['+', '−']); if (op === '−' && a <= b) return NOQ;
        return q(`${P(a, e)} ${op} ${P(b, e)} ${op === '+' ? 'yigʻindining' : 'ayirmaning'} oxirgi raqamini toping.`, mod10(last(a, e) + (op === '+' ? 1 : -1) * last(b, e)),
          () => Number(((op === '+' ? BigInt(a) ** BigInt(e) + BigInt(b) ** BigInt(e) : BigInt(a) ** BigInt(e) - BigInt(b) ** BigInt(e)) % 10n + 10n) % 10n), `l8|${a}|${b}|${e}|${op}`); }
    ],
    B: [
      () => { const a = pick([ri(2, 99), ri(100, 9999)]), e = ri(10, 2000); return q(`${P(a, e)} sonining oxirgi raqamini toping.`, last(a, e), () => lastB(a, e), `l9|${a}|${e}`); },
      () => { const a = ri(2, 40), b = ri(2, 40), m = ri(3, 100), n = ri(3, 100), op = pick(['+', '·', '−']);
        if (op === '−' && BigInt(a) ** BigInt(m) <= BigInt(b) ** BigInt(n)) return NOQ;
        const x = last(a, m), y = last(b, n), ans = op === '+' ? mod10(x + y) : op === '·' ? x * y % 10 : mod10(x - y);
        const A = BigInt(a) ** BigInt(m), B = BigInt(b) ** BigInt(n);
        return q(`${P(a, m)} ${op} ${P(b, n)} ${op === '+' ? 'yigʻindining' : op === '·' ? 'koʻpaytmaning' : 'ayirmaning'} oxirgi raqamini toping.`, ans,
          () => Number((op === '+' ? A + B : op === '·' ? A * B : A - B) % 10n), `l10|${a}|${m}|${op}|${b}|${n}`); },
      () => { const mode = pick(['all', 'range', 'prod']);
        if (mode === 'all') { const n = ri(3, 100); let s = 0; for (let i = 1; i <= Math.min(n, 4); i++) s += [1, 2, 6, 24][i - 1];
          return q(`1! + 2! + 3! + … + ${n}! yigʻindining oxirgi raqamini toping.`, s % 10, () => { let t = 0n; for (let i = 1; i <= n; i++) t += factB(i); return Number(t % 10n); }, `l11|a|${n}`); }
        if (mode === 'range') { const a = ri(5, 9), b = a + ri(2, 4); return q(`${range(a, b).map(i => i + '!').join(' + ')} yigʻindining oxirgi raqamini toping.`, 0, () => Number(range(a, b).reduce((t, i) => t + factB(i), 0n) % 10n), `l11|r|${a}|${b}`); }
        const a = ri(3, 4), c = ri(7, 29); return q(`${a}! · ${c} koʻpaytmaning oxirgi raqamini toping.`, [6, 24][a - 3] * c % 10, () => Number(factB(a) * BigInt(c) % 10n), `l11|p|${a}|${c}`); },
      () => { const mode = pick(['lin', 'sq']);
        if (mode === 'lin') { const n = ri(20, 300); return q(`1 + 2 + 3 + … + ${n} yigʻindining oxirgi raqamini toping.`, (n * (n + 1) / 2) % 10, () => { let s = 0; for (let i = 1; i <= n; i++) s += i; return s % 10; }, `l12|l|${n}`); }
        const n = ri(10, 999); return q(`${P(1, 2)} + ${P(2, 2)} + ${P(3, 2)} + … + ${P(n, 2)} yigʻindining oxirgi raqamini toping.`, Number(BigInt(n) * BigInt(n + 1) * BigInt(2 * n + 1) / 6n % 10n),
          () => { let s = 0; for (let i = 1; i <= n; i++) s = (s + i * i) % 10; return s; }, `l12|s|${n}`); },
      () => { const t = pick([
        () => { const a = ri(5, 15), b = ri(20, 50), c = ri(5, b * a - 1); return [`Sayohat uchun ${a} ta avtobusga ${b} nafardan oʻquvchi joylashtirildi. Ulardan ${c} nafari sayohatga bormadi. Borgan oʻquvchilar sonining oxirgi raqamini toping.`, a * b - c]; },
        () => { const a = ri(10, 30), b = ri(10, 40), c = ri(5, 60); return [`Kutubxonadagi ${a} ta javonning har birida ${b} tadan kitob bor edi. Kutubxonaga yana ${c} ta kitob keltirildi. Jami kitoblar sonining oxirgi raqamini toping.`, a * b + c]; },
        () => { const a = ri(10, 60), b = ri(10, 99), c = ri(10, 99), d = ri(10, 99); return [`Zavodda ${a} ta katta quti bor. Har birida ${b} ta kichik quti, har bir kichik qutida ${c} ta detal bor. Ularning ${d} tasi nuqsonli chiqdi. Sifatli detallar sonining oxirgi raqamini toping.`, a * b * c - d]; },
        () => { const a = ri(10, 50), b = ri(10, 70), c = ri(10, 40); return [`Bogʻdagi ${a} ta qatorda ${b} tadan daraxt bor. Har bir daraxtdan ${c} tadan meva terildi. Jami mevalar sonining oxirgi raqamini toping.`, a * b * c]; }])();
        const [text, val] = t; if (val <= 0) return NOQ; return q(text, val % 10, () => Number(BigInt(val) % 10n), `l13|${text}`); },
      () => { const k = ri(3, 4), base = ri(10, 30); const terms = range(1, k).map(i => [base + i - 1, i]); const ans = mod10(terms.reduce((s, [b, e]) => s + last(b, e), 0));
        return q(`${terms.map(([b, e]) => P(b, e)).join(' + ')} yigʻindining oxirgi raqamini toping.`, ans, () => Number(terms.reduce((s, [b, e]) => s + BigInt(b) ** BigInt(e), 0n) % 10n), `l14|${base}|${k}`); }
    ],
    A: [
      () => { const a = pick([ri(2, 99), ri(1000, 999999999)]), e = ri(2000, 2030); if (dull(a)) return NOQ; return q(`${P(a, e)} sonining oxirgi raqamini toping.`, last(a, e), () => lastB(a, e), `l15|${a}|${e}`); },
      () => { const ts = range(1, 3).map(() => [ri(2, 99), ri(20, 3000)]); if (ts.some(([b]) => b % 10 === 0) || ts.filter(([b]) => dull(b)).length > 1) return NOQ; const ans = mod10(ts.reduce((s, [b, e]) => s + last(b, e), 0));
        return q(`${ts.map(([b, e]) => P(b, e)).join(' + ')} yigʻindining oxirgi raqamini toping.`, ans, () => ts.reduce((s, [b, e]) => s + lastB(b, e), 0) % 10, `l16|${ts}`); },
      () => { const a = ri(3, 19), b = ri(2, a - 1), m = ri(500, 2030), n = m - ri(0, 3); if (dull(a) && dull(b)) return NOQ;
        if (m * Math.log(a) <= n * Math.log(b) + 5) return NOQ;
        return q(`${P(a, m)} − ${P(b, n)} ayirmaning oxirgi raqamini toping.`, mod10(last(a, m) - last(b, n)), () => mod10(lastB(a, m) - lastB(b, n)), `l17|${a}|${m}|${b}|${n}`); },
      () => { const mode = pick(['sumMul', 'mulSum']);
        const [a, b, c] = [ri(2, 40), ri(2, 40), ri(2, 40)], [m, n, k] = [ri(10, 90), ri(10, 90), ri(10, 90)]; if ([a, b, c].some(dull)) return NOQ;
        if (mode === 'sumMul') return q(`(${P(a, m)} + ${P(b, n)}) · ${P(c, k)} ifodaning oxirgi raqamini toping.`, mod10(last(a, m) + last(b, n)) * last(c, k) % 10,
          () => Number((BigInt(a) ** BigInt(m) + BigInt(b) ** BigInt(n)) * BigInt(c) ** BigInt(k) % 10n), `l18|s|${a}|${m}|${b}|${n}|${c}|${k}`);
        return q(`${P(a, m)} · ${P(b, n)} + ${P(c, k)} ifodaning oxirgi raqamini toping.`, mod10(last(a, m) * last(b, n) + last(c, k)),
          () => Number((BigInt(a) ** BigInt(m) * BigInt(b) ** BigInt(n) + BigInt(c) ** BigInt(k)) % 10n), `l18|m|${a}|${m}|${b}|${n}|${c}|${k}`); },
      () => { // daraja koʻrsatkichi ham daraja
        const mode = pick(['tower', 'towerPlus', 'fact']);
        if (mode === 'tower') { const a = ri(2, 9), b = ri(2, 9), c = ri(1, 3); const E = BigInt(b) ** BigInt(c); if (E > 400000000n) return NOQ;
          return q(`${a}<sup>${P(b, c)}</sup> sonining oxirgi raqamini toping.`, last(a, E), () => lastB(a, E), `l19|t|${a}|${b}|${c}`); }
        if (mode === 'towerPlus') { const a = ri(2, 9), b = ri(2, 5), c = ri(2, 4), d = ri(1, 9); const E = BigInt(b) ** BigInt(c) + BigInt(d);
          return q(`${a}<sup>${P(b, c)} + ${d}</sup> sonining oxirgi raqamini toping.`, last(a, E), () => lastB(a, E), `l19|p|${a}|${b}|${c}|${d}`); }
        const a = ri(2, 9), f = ri(3, 6); const E = factB(f);
        return q(`${a}<sup>${f}!</sup> sonining oxirgi raqamini toping.`, last(a, E), () => lastB(a, E), `l19|f|${a}|${f}`); },
      () => { const mode = pick(['geo', 'sq', 'cube']);
        if (mode === 'geo') { const a = ri(2, 9), n = ri(8, 60); let s = 0; for (let i = 1; i <= n; i++) s += last(a, i);
          return q(`${P(a, 1)} + ${P(a, 2)} + ${P(a, 3)} + … + ${P(a, n)} yigʻindining oxirgi raqamini toping.`, s % 10, () => { let t = 0n; for (let i = 1; i <= n; i++) t += BigInt(a) ** BigInt(i); return Number(t % 10n); }, `l20|g|${a}|${n}`); }
        const n = ri(10, 1000), e = mode === 'sq' ? 2 : 3; const N = BigInt(n);
        const ans = e === 2 ? Number(N * (N + 1n) * (2n * N + 1n) / 6n % 10n) : Number((N * (N + 1n) / 2n) ** 2n % 10n);
        return q(`${P(1, e)} + ${P(2, e)} + ${P(3, e)} + … + ${P(n, e)} yigʻindining oxirgi raqamini toping.`, ans, () => { let t = 0; for (let i = 1; i <= n; i++) t = (t + (i % 10) ** e) % 10; return t; }, `l20|${e}|${n}`); },
      () => { const mode = pick(['odd', 'oddsq', 'dbl']);
        if (mode === 'odd') { const n = 2 * ri(3, 50) + 1; return q(`1! + 3! + 5! + … + ${n}! yigʻindining oxirgi raqamini toping.`, 7, () => { let t = 0n; for (let i = 1; i <= n; i += 2) t += factB(i); return Number(t % 10n); }, `l21|o|${n}`); }
        if (mode === 'oddsq') { const n = 2 * ri(3, 45) + 1; return q(`(1! + 3! + 5! + … + ${n}!)<sup>2</sup> sonining oxirgi raqamini toping.`, 9, () => { let t = 0n; for (let i = 1; i <= n; i += 2) t += factB(i); return Number(t * t % 10n); }, `l21|q|${n}`); }
        const n = 2 * ri(5, 25) - 1; // 1 + 1·3 + 1·3·5 + … + 1·3·…·n
        let s = 0, p = 1; for (let i = 1; i <= n; i += 2) { p = p * i % 10; s = (s + p) % 10; }
        return q(`1 + 1·3 + 1·3·5 + … + 1·3·5·…·${n} yigʻindining oxirgi raqamini toping.`, s, () => { let t = 0n, pr = 1n; for (let i = 1n; i <= BigInt(n); i += 2n) { pr *= i; t += pr; } return Number(t % 10n); }, `l21|d|${n}`); },
      () => { // boʻluvchilar orqali murakkab ifoda
        const n = pick([84, 105, 100, 64, 18, 60, 90, 72, 126, 150]), k = dCnt(n), S = factor(n).reduce((a, [p]) => a + p, 0), e = ri(3, 9);
        const mode = pick(['kS', 'Sk']);
        if (mode === 'kS') return q(`${n} sonining natural boʻluvchilari sonini ${X('k')}, turli tub boʻluvchilari yigʻindisini ${X('S')} deb oling. (${X('k')} + ${X('S')})<sup>${e}</sup> sonining oxirgi raqamini toping.`, last(k + S, e),
          () => lastB(divsB(n).length + primeDivsB(n).reduce((a, b) => a + b, 0), e), `l22|a|${n}|${e}`);
        const c = ri(2, 9); return q(`${n} sonining natural boʻluvchilari sonini ${X('k')}, turli tub boʻluvchilari yigʻindisini ${X('S')} deb oling. ${X('S')}<sup>${X('k')}</sup> · ${c} ifodaning oxirgi raqamini toping.`, last(S, k) * c % 10,
          () => Number(BigInt(primeDivsB(n).reduce((a, b) => a + b, 0)) ** BigInt(divsB(n).length) * BigInt(c) % 10n), `l22|b|${n}|${c}`); },
      () => { const a = ri(5, 40), b = ri(5, 60); if (gcd(a, b) !== 1) return NOQ; const m = a * b, c = ri(1, 9), e = ri(3, 12);
        return q(`${a} va ${b} sonlari oʻzaro tub. Ularning EKUKini ${X('m')} deb olib, (${X('m')} + ${c})<sup>${e}</sup> sonining oxirgi raqamini toping.`, last(m + c, e),
          () => Number(BigInt(lcmB(a, b) + c) ** BigInt(e) % 10n), `l23|${a}|${b}|${c}|${e}`); },
      () => { const a = ri(2, 12), b = ri(2, 12), m = ri(20, 120), n = ri(20, 120), k = ri(2, 60); if (dull(a) && dull(b)) return NOQ;
        return q(`(${P(a, m)} + ${P(b, n)})<sup>${k}</sup> ifodaning oxirgi raqamini toping.`, last(mod10(last(a, m) + last(b, n)), k),
          () => powModBig(BigInt(a) ** BigInt(m) + BigInt(b) ** BigInt(n), k, 10), `l24|${a}|${m}|${b}|${n}|${k}`); }
    ]
  };

  /* ---------- tekshiruv va tanlash ---------- */
  const TOPICS = {
    tub: { name: 'Tub va murakkab sonlar, boʻlinish belgilari', gen: T1 },
    ekub: { name: 'EKUB va EKUK', gen: T2 },
    bol: { name: 'Sonning boʻluvchilari', gen: T3 },
    oxr: { name: 'Oxirgi raqam', gen: T4 }
  };
  const stats = { made: 0, stage1: 0, stage2: 0, error: 0 };
  // Ikki bosqichli tekshiruv
  function verify(qq, used) {
    if (!qq) return 'none';
    // 1-bosqich: javobni mustaqil usul bilan qayta hisoblash
    let second;
    try { second = qq.check(); } catch (e) { return 'stage1-error'; }
    if (second !== qq.ans) return 'stage1';
    // 2-bosqich: savolning toʻgʻriligi
    const a = qq.ans;
    if (!Number.isSafeInteger(a) || a < 0 || String(a).length > 6) return 'stage2';
    if (!qq.text || qq.text.length > 420 || /undefined|NaN|Infinity/.test(qq.text)) return 'stage2';
    if (used && used.has(qq.key)) return 'stage2';
    if (qq.valid && !qq.valid()) return 'stage2';
    return 'ok';
  }
  /* Savol uslubi: generator kaliti, sonlar olib tashlanadi (masalan "dig|#a|min") */
  function styleOf(key) {
    return key.split('|').map((p, i) => i === 0 ? p : /^[\d.,\-\s]+$/.test(p) ? '' : p.replace(/\d+/g, '#')).filter(Boolean).join('|');
  }
  /* like: { gi, style } berilsa — xuddi shu uslubdagi yangi savol (boshqa sonlar bilan) */
  function make(topic, level, used, like) {
    const gens = TOPICS[topic].gen[level];
    let fallback = null;
    for (let tries = 0; tries < (like ? 800 : 400); tries++) {
      const gi = like && tries < 700 ? like.gi : Math.floor(Math.random() * gens.length);
      let qq = null;
      try { qq = gens[gi](); } catch (e) { stats.error++; continue; }
      if (!qq) continue;
      stats.made++;
      const r = verify(qq, used);
      if (r !== 'ok') { if (r.startsWith('stage1')) stats.stage1++; else stats.stage2++; continue; }
      const res = { text: qq.text, ans: qq.ans, topic, topicName: TOPICS[topic].name, level, key: qq.key, gi, style: styleOf(qq.key) };
      // avval aynan shu uslub, topilmasa — shu generatorning boshqa koʻrinishi
      if (like && (res.style !== like.style || gi !== like.gi)) { if (!fallback && gi === like.gi) fallback = res; if (tries < 700) continue; }
      if (used) used.add(res.key);
      return res;
    }
    if (fallback && used) used.add(fallback.key);
    return fallback;
  }
  return { make, verify, styleOf, TOPICS, stats, _gens: TOPICS };
})();

/* =====================================================================
   3. Ovoz effektlari (Web Audio, fayllarsiz)
   ===================================================================== */
class Sfx {
  constructor() { this.on = true; this.ctx = null; }
  init() {
    if (this.ctx) { if (this.ctx.state === 'suspended') this.ctx.resume(); return; }
    const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return;
    const c = this.ctx = new AC();
    this.out = c.createGain(); this.out.gain.value = this.on ? 0.85 : 0; this.out.connect(c.destination);
    const len = c.sampleRate * 2, buf = c.createBuffer(1, len, c.sampleRate), d = buf.getChannelData(0);
    for (let i = 0; i < len; i++) d[i] = Math.random() * 2 - 1;
    this.noiseBuf = buf;
    // zal shovqini (doimiy, past)
    const src = c.createBufferSource(); src.buffer = buf; src.loop = true;
    const bp = c.createBiquadFilter(); bp.type = 'bandpass'; bp.frequency.value = 560; bp.Q.value = 0.5;
    this.amb = c.createGain(); this.amb.gain.value = 0.04;
    src.connect(bp).connect(this.amb).connect(this.out); src.start();
  }
  setOn(v) { this.on = v; if (this.out) this.out.gain.setTargetAtTime(v ? 0.85 : 0, this.ctx.currentTime, 0.05); }
  noise(dur, type, f, q, peak, attack = 0.01, when = 0, sweepTo = 0) {
    const c = this.ctx; if (!c) return;
    const t = c.currentTime + when;
    const s = c.createBufferSource(); s.buffer = this.noiseBuf;
    const fl = c.createBiquadFilter(); fl.type = type; fl.Q.value = q; fl.frequency.setValueAtTime(f, t);
    if (sweepTo) fl.frequency.exponentialRampToValueAtTime(sweepTo, t + dur);
    const g = c.createGain();
    g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(peak, t + attack); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
    s.connect(fl).connect(g).connect(this.out); s.start(t, Math.random()); s.stop(t + dur + 0.05);
  }
  tone(freq, dur, type = 'sine', peak = 0.2, when = 0, toFreq = 0) {
    const c = this.ctx; if (!c) return;
    const t = c.currentTime + when;
    const o = c.createOscillator(); o.type = type; o.frequency.setValueAtTime(freq, t);
    if (toFreq) o.frequency.exponentialRampToValueAtTime(toFreq, t + dur);
    const g = c.createGain();
    g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(peak, t + 0.005); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
    o.connect(g).connect(this.out); o.start(t); o.stop(t + dur + 0.05);
  }
  click() { this.tone(950, 0.04, 'square', 0.02); }
  /* Boks gongi: metall qoʻngʻiroqning nogarmonik obertonlari, uzoq soʻnadi */
  bell(times = 1) {
    for (let k = 0; k < times; k++) {
      const w = k * 0.42;
      this.noise(0.03, 'highpass', 3000, 0.7, 0.25, 0.001, w);
      [[812, 2.6, 0.32], [1625, 1.9, 0.14], [2240, 1.4, 0.12], [3390, 0.9, 0.07], [4410, 0.6, 0.05]].forEach(([f, d, p]) => this.tone(f, d, 'sine', p, w));
    }
  }
  whoosh(when = 0) { this.noise(0.16, 'bandpass', 500, 1.2, 0.12, 0.05, when, 1800); }
  /* Zarba tekkanda: qoʻlqopning boʻgʻiq "gup" ovozi */
  punch(power = 1) {
    this.tone(105, 0.16, 'sine', 0.75 * power, 0, 42);
    this.noise(0.1, 'lowpass', 700, 0.8, 0.55 * power, 0.002);
    this.noise(0.04, 'bandpass', 2400, 1, 0.18 * power, 0.001);
  }
  /* Zarba toʻsilganda: qoʻlqopga qoʻlqop — qisqa, quruqroq ovoz */
  block() {
    this.noise(0.07, 'bandpass', 1300, 1.4, 0.45, 0.001);
    this.tone(210, 0.07, 'triangle', 0.25, 0, 140);
  }
  voices(vowel, dur, peak, f0, f1, n = 16, when = 0) {
    const c = this.ctx; if (!c) return;
    const t = c.currentTime + when;
    const F = { a: [760, 1250], u: [330, 780], o: [480, 900] }[vowel];
    const bus = c.createGain(); bus.gain.value = 1 / n;
    const env = c.createGain();
    env.gain.setValueAtTime(0.0001, t); env.gain.exponentialRampToValueAtTime(peak, t + 0.3);
    env.gain.setValueAtTime(peak, t + dur * 0.55); env.gain.exponentialRampToValueAtTime(0.0001, t + dur);
    F.forEach((fq, i) => {
      const bp = c.createBiquadFilter(); bp.type = 'bandpass'; bp.frequency.value = fq; bp.Q.value = i ? 7 : 4;
      const g = c.createGain(); g.gain.value = i ? 0.6 : 1;
      bus.connect(bp).connect(g).connect(env);
    });
    env.connect(this.out);
    for (let i = 0; i < n; i++) {
      const o = c.createOscillator(); o.type = 'sawtooth';
      const r = rand(0.82, 1.3);
      o.frequency.setValueAtTime(f0 * r, t); o.frequency.exponentialRampToValueAtTime(f1 * r, t + dur);
      const lfo = c.createOscillator(); lfo.frequency.value = rand(4, 7);
      const lg = c.createGain(); lg.gain.value = f0 * r * 0.025;
      lfo.connect(lg).connect(o.frequency);
      o.connect(bus); o.start(t + rand(0, 0.15)); lfo.start(t); o.stop(t + dur + 0.1); lfo.stop(t + dur + 0.1);
    }
  }
  swell(level, hold) {
    if (!this.amb) return;
    const g = this.amb.gain, t = this.ctx.currentTime;
    g.cancelScheduledValues(t); g.setValueAtTime(g.value, t);
    g.linearRampToValueAtTime(level, t + 0.2); g.setValueAtTime(level, t + hold);
    g.linearRampToValueAtTime(0.04, t + hold + 1.8);
  }
  /* Kuchli zarbadan keyin olomonning "ooo!" degan hayqirigʻi */
  ooh() { this.swell(0.11, 0.6); this.voices('o', 1.3, 0.28, 240, 200, 12, 0.05); }
  cheer() {
    this.swell(0.22, 3.2);
    this.noise(4.2, 'bandpass', 1050, 0.45, 0.8, 0.2);
    this.noise(3.6, 'bandpass', 2300, 0.8, 0.3, 0.3);
    this.voices('a', 3.6, 0.5, 300, 360, 18);
  }
  count() { this.tone(660, 0.12, 'square', 0.06); }
  good() { this.tone(880, 0.09, 'sine', 0.12); this.tone(1320, 0.12, 'sine', 0.1, 0.07); }
  bad() { this.tone(240, 0.16, 'triangle', 0.14); this.tone(180, 0.2, 'triangle', 0.12, 0.12); }
}

/* =====================================================================
   4. Teksturalar (kanvasda chiziladi)
   ===================================================================== */
const FONT = '"Saira Condensed", "Arial Narrow", Impact, sans-serif';
function canvasTex(w, h, draw, srgb = true) {
  const c = document.createElement('canvas'); c.width = w; c.height = h;
  draw(c.getContext('2d'), w, h);
  const t = new THREE.CanvasTexture(c);
  if (srgb) t.colorSpace = THREE.SRGBColorSpace;
  t.userData.redraw = () => { draw(c.getContext('2d'), w, h); t.needsUpdate = true; };
  return t;
}
/* Ring polotnosi: koʻk-kulrang, markazda logotip, burchaklarda rangli uchburchaklar */
const matTexture = () => canvasTex(1024, 1024, (g, w, h) => {
  const gr = g.createRadialGradient(w / 2, h / 2, 60, w / 2, h / 2, w * 0.72);
  gr.addColorStop(0, '#2b5aa6'); gr.addColorStop(1, '#183a73');
  g.fillStyle = gr; g.fillRect(0, 0, w, h);
  // polotno toʻqimasi
  for (let i = 0; i < 9000; i++) { g.fillStyle = `rgba(255,255,255,${Math.random() * 0.035})`; g.fillRect(Math.random() * w, Math.random() * h, 2, 2); }
  for (let i = 0; i < 40; i++) { g.fillStyle = `rgba(0,0,20,${Math.random() * 0.05})`; g.beginPath(); g.ellipse(Math.random() * w, Math.random() * h, rand(20, 90), rand(10, 50), rand(0, 3), 0, 7); g.fill(); }
  g.save(); g.translate(w / 2, h / 2);
  g.strokeStyle = 'rgba(255,255,255,0.55)'; g.lineWidth = 8; g.beginPath(); g.arc(0, 0, 230, 0, Math.PI * 2); g.stroke();
  g.lineWidth = 3; g.beginPath(); g.arc(0, 0, 212, 0, Math.PI * 2); g.stroke();
  g.textAlign = 'center'; g.textBaseline = 'middle';
  g.fillStyle = 'rgba(255,255,255,0.82)'; g.font = `700 120px ${FONT}`; g.fillText('MATH', 0, -58);
  g.fillStyle = 'rgba(242,184,75,0.92)'; g.fillText('BOXING', 0, 62);
  g.fillStyle = 'rgba(255,255,255,0.6)'; g.font = `600 34px ${FONT}`; g.fillText('SONLAR NAZARIYASI', 0, 150);
  g.font = `700 40px ${FONT}`; g.fillStyle = 'rgba(255,255,255,0.45)';
  ['p', 'EKUB', 'EKUK', 'd(n)'].forEach((s, i) => { const a = i * Math.PI / 2 + Math.PI / 4; g.fillText(s, Math.cos(a) * 330, Math.sin(a) * 330); });
  g.restore();
  // burchaklar: qizil (chap-orqa), koʻk (oʻng-orqa), oq (old)
  const tri = (x, y, sx, sy, col) => { g.fillStyle = col; g.beginPath(); g.moveTo(x, y); g.lineTo(x + sx * 150, y); g.lineTo(x, y + sy * 150); g.closePath(); g.fill(); };
  tri(0, 0, 1, 1, 'rgba(200,16,46,0.85)'); tri(w, 0, -1, 1, 'rgba(31,86,214,0.9)');
  tri(0, h, 1, -1, 'rgba(255,255,255,0.7)'); tri(w, h, -1, -1, 'rgba(255,255,255,0.7)');
  g.strokeStyle = 'rgba(255,255,255,0.25)'; g.lineWidth = 6; g.strokeRect(14, 14, w - 28, h - 28);
});
/* Ring osti yubkasi (apron) yozuvi */
const apronTexture = () => canvasTex(2048, 256, (g, w, h) => {
  const gr = g.createLinearGradient(0, 0, 0, h); gr.addColorStop(0, '#101a33'); gr.addColorStop(1, '#070b16');
  g.fillStyle = gr; g.fillRect(0, 0, w, h);
  g.fillStyle = '#c8102e'; g.fillRect(0, 0, w, 14); g.fillStyle = '#1f56d6'; g.fillRect(0, h - 14, w, 14);
  g.textBaseline = 'middle'; g.textAlign = 'center';
  const parts = [['MATH BOXING', '#f2b84b'], ['TUB SONLAR · EKUB · EKUK', '#e8ecf3'], ['OXIRGI RAQAM', '#7fb2ff'], ['MATH BOXING', '#f2b84b']];
  const slot = w / parts.length;
  parts.forEach(([t, c], i) => {
    let size = 104; g.font = `700 ${size}px ${FONT}`;
    while (g.measureText(t).width > slot * 0.86 && size > 30) { size -= 4; g.font = `700 ${size}px ${FONT}`; }
    g.fillStyle = c; g.fillText(t, (i + 0.5) * slot, h / 2 + 4);
  });
});
const glowTexture = () => canvasTex(128, 128, (g, w) => {
  const gr = g.createRadialGradient(w / 2, w / 2, 0, w / 2, w / 2, w / 2);
  gr.addColorStop(0, 'rgba(255,255,255,1)'); gr.addColorStop(0.2, 'rgba(255,246,220,0.7)');
  gr.addColorStop(0.5, 'rgba(255,236,200,0.15)'); gr.addColorStop(1, 'rgba(255,236,200,0)');
  g.fillStyle = gr; g.fillRect(0, 0, w, w);
});
/* Projektor nuri (havo changida koʻrinadigan konus): yuqoridan pastga xiralashadi */
const beamTexture = () => canvasTex(4, 256, (g, w, h) => {
  const gr = g.createLinearGradient(0, 0, 0, h);
  gr.addColorStop(0, 'rgba(255,248,230,0.0)'); gr.addColorStop(0.15, 'rgba(255,248,230,0.05)'); gr.addColorStop(1, 'rgba(255,248,230,0.5)');
  g.fillStyle = gr; g.fillRect(0, 0, w, h);
});

/* =====================================================================
   5. Bokschi — real odam modeli, qoʻlqoplar va harakatlar
   Model: Ready Player Me avatari (yuz, koʻz, soch, teri teksturalari bilan)
   Yurish, kutish, quvonish — studiyada yozib olingan harakatlar (mocap).
   Boks turishi, zarbalar (jeb, kross, xuk, apperkot), himoya, zarbadan
   chayqalish va nokaut — suyaklarni hisoblab burish orqali:
   qoʻllar uchun "ikki boʻgʻinli IK" — qoʻlqop markazi berilgan nuqtaga
   aniq yetib boradi (masalan, raqibning yuziga yoki qoʻlqopiga).
   ===================================================================== */
const RAW = 'https://raw.githubusercontent.com/';
const RPM_ANIM = RAW + 'readyplayerme/animation-library/master/masculine/glb/';
// Har bir fayl uchun bir nechta manzil: birinchisi ishlamasa, keyingisi sinab koʻriladi
const ASSETS = {
  avatar: ['assets/avatar.glb', RAW + 'wass08/r3f-lipsync-tutorial/main/public/models/646d9dcdc8a5f5bddbfac913.glb'],
  idle: ['assets/idle.glb', RPM_ANIM + 'idle/M_Standing_Idle_001.glb'],
  walk: ['assets/walk.glb', RPM_ANIM + 'locomotion/M_Walk_001.glb'],
  hooray: ['assets/hooray.glb', RPM_ANIM + 'expression/M_Standing_Expressions_010.glb'],
  flex: ['assets/flex.glb', RPM_ANIM + 'expression/M_Standing_Expressions_006.glb'],
  fans: ['assets/fans.glb', RPM_ANIM + 'expression/M_Standing_Expressions_013.glb'],
  upset: ['assets/upset.glb', RPM_ANIM + 'expression/M_Standing_Expressions_007.glb']
};
const ONE_SHOT = ['hooray', 'flex', 'fans', 'upset'];

/* Burchak ranglari: qizil (1-oʻyinchi) va koʻk (2-oʻyinchi) — havaskorlar boksidagidek mayka, trusi, qoʻlqop */
const LOOKS = [
  { top: 0xc8102e, bottom: 0xb70f2a, band: 0xf4f4f4, boots: 0x16181e, sock: 0xf2f2f2, shoes: 0x16181e, glove: 0xd3132f, hair: 1 },
  { top: 0x1f56d6, bottom: 0x1a48b8, band: 0xf4f4f4, boots: 0x16181e, sock: 0xf2f2f2, shoes: 0x16181e, glove: 0x1d4fd8, hair: 0.4, skin: [0.86, 0.73, 0.64] }
];
function dress(m, look) {
  const solid = c => { m.map = null; m.color.setHex(c); m.needsUpdate = true; };
  if (m.name === 'Wolf3D_Outfit_Top') { solid(look.top); m.roughness = 0.62; }
  else if (m.name === 'Wolf3D_Outfit_Bottom') { solid(look.bottom); m.roughness = 0.4; }
  else if (m.name === 'Wolf3D_Outfit_Footwear') solid(look.shoes);
  else if (m.name === 'Wolf3D_Hair' && look.hair !== 1) m.color.multiplyScalar(look.hair);
  else if ((m.name === 'Wolf3D_Skin' || m.name === 'Wolf3D_Body') && look.skin) m.color.setRGB(...look.skin);
}
const GET = ['getX', 'getY', 'getZ', 'getW'];
/* Oyoqlarga baland boks botinkasi va uning ustida oq paypoq chizigʻi (shader orqali) */
function addBoots(mesh, look) {
  const g = mesh.geometry, sk = mesh.skeleton;
  if (!g.attributes.legM) {
    sk.update(); mesh.updateMatrixWorld(true);
    const knee = sk.bones.find(b => b.name === 'LeftLeg');
    g.userData.kneeY = knee ? knee.getWorldPosition(V()).y : 0.55;
    const si = g.attributes.skinIndex, sw = g.attributes.skinWeight, n = si.count, mk = new Float32Array(n), ys = new Float32Array(n), p = V();
    const legBones = new Set(['LeftLeg', 'RightLeg', 'LeftFoot', 'RightFoot', 'LeftToeBase', 'RightToeBase']);
    for (let i = 0; i < n; i++) {
      let leg = 0;
      for (let c = 0; c < 4; c++) { const b = sk.bones[si[GET[c]](i)]; if (b && legBones.has(b.name)) leg += sw[GET[c]](i); }
      mk[i] = leg; mesh.getVertexPosition(i, p); mesh.localToWorld(p); ys[i] = p.y;
    }
    g.setAttribute('legM', new THREE.BufferAttribute(mk, 1));
    g.setAttribute('pY', new THREE.BufferAttribute(ys, 1));
  }
  const top = g.userData.kneeY - 0.2;
  const m = mesh.material, bootC = new THREE.Color(look.boots), sockC = new THREE.Color(look.sock);
  m.customProgramCacheKey = () => 'boots';
  m.onBeforeCompile = sh => {
    Object.assign(sh.uniforms, { bootColor: { value: bootC }, sockColor: { value: sockC }, bootTop: { value: top } });
    sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nattribute float legM;\nattribute float pY;\nvarying float vLM;\nvarying float vPY;')
      .replace('#include <begin_vertex>', '#include <begin_vertex>\nvLM = legM; vPY = pY;');
    sh.fragmentShader = sh.fragmentShader.replace('#include <common>', '#include <common>\nvarying float vLM;\nvarying float vPY;\nuniform vec3 bootColor;\nuniform vec3 sockColor;\nuniform float bootTop;')
      .replace('#include <map_fragment>', '#include <map_fragment>\nif (vLM > 0.5 && vPY < bootTop + 0.035) diffuseColor.rgb = vPY < bootTop ? bootColor * (0.75 + 0.25 * step(0.5, fract(vPY * 28.0))) : sockColor;');
  };
  m.needsUpdate = true;
}
/* Boks trusisining oq kamari (yuqori 5 sm) */
function paintTrunks(mesh, look) {
  const g = mesh.geometry;
  if (!g.attributes.pY) {
    mesh.skeleton.update(); mesh.updateMatrixWorld(true);
    const n = g.attributes.position.count, ys = new Float32Array(n), p = V();
    let maxY = -Infinity;
    for (let i = 0; i < n; i++) { mesh.getVertexPosition(i, p); mesh.localToWorld(p); ys[i] = p.y; maxY = Math.max(maxY, p.y); }
    g.setAttribute('pY', new THREE.BufferAttribute(ys, 1));
    g.userData.maxY = maxY;
  }
  const m = mesh.material, band = new THREE.Color(look.band), hem = g.userData.maxY - 0.05;
  m.customProgramCacheKey = () => 'trunks';
  m.onBeforeCompile = sh => {
    sh.uniforms.bandColor = { value: band }; sh.uniforms.hemY = { value: hem };
    sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nattribute float pY;\nvarying float vPY;')
      .replace('#include <begin_vertex>', '#include <begin_vertex>\nvPY = pY;');
    sh.fragmentShader = sh.fragmentShader.replace('#include <common>', '#include <common>\nvarying float vPY;\nuniform vec3 bandColor;\nuniform float hemY;')
      .replace('#include <map_fragment>', '#include <map_fragment>\nif (vPY > hemY) diffuseColor.rgb = bandColor * (vPY < hemY + 0.008 ? 0.8 : 1.0);');
  };
  m.needsUpdate = true;
}
/* Boks qoʻlqopi: yumaloq "musht" qismi, bosh barmoq, manjet va oq tasma.
   Mahalliy oʻqlar: +Y — bilakdan barmoqlar tomon */
function makeGlove(color) {
  const g = new THREE.Group();
  const mat = new THREE.MeshPhysicalMaterial({ color, roughness: 0.3, clearcoat: 0.7, clearcoatRoughness: 0.2, envMapIntensity: 0.9 });
  const white = new THREE.MeshStandardMaterial({ color: 0xf2f2f2, roughness: 0.5 });
  const fist = new THREE.Mesh(new THREE.SphereGeometry(0.062, 28, 18), mat);
  fist.scale.set(1.02, 1.42, 1.12); fist.position.set(0, 0.09, 0.004);
  const cuff = new THREE.Mesh(new THREE.CylinderGeometry(0.05, 0.047, 0.1, 24), mat); cuff.position.y = 0.0;
  const band = new THREE.Mesh(new THREE.CylinderGeometry(0.0512, 0.0512, 0.028, 24), white); band.position.y = 0.012;
  const thumb = new THREE.Mesh(new THREE.CapsuleGeometry(0.022, 0.05, 6, 12), mat);
  thumb.position.set(0, 0.075, 0.052); thumb.rotation.x = 0.35; thumb.name = 'thumb';
  for (const o of [fist, cuff, band, thumb]) { o.castShadow = true; g.add(o); }
  g.userData.center = V(0, 0.09, 0);
  return g;
}
/* Animatsiyani joyida bajariladigan qilamiz (faqat Hips balandligi qoladi) */
function prepClip(clip) {
  clip.tracks = clip.tracks.filter(t => (!t.name.endsWith('.position') || t.name.startsWith('Hips.')) && !t.name.endsWith('.scale'));
  const hp = clip.tracks.find(t => t.name === 'Hips.position');
  if (hp) { const v = hp.values, x0 = v[0], z0 = v[2]; for (let i = 0; i < v.length; i += 3) { v[i] = x0; v[i + 2] = z0; } }
  return clip;
}

const BONES = ['Hips', 'Spine', 'Spine1', 'Spine2', 'Neck', 'Head', 'LeftArm', 'RightArm', 'LeftForeArm', 'RightForeArm',
  'LeftHand', 'RightHand', 'LeftUpLeg', 'RightUpLeg', 'LeftLeg', 'RightLeg', 'LeftFoot', 'RightFoot', 'LeftToeBase', 'RightToeBase'];
const FINGERS = ['Thumb1', 'Index1', 'Middle1', 'Ring1', 'Pinky1'];

/* Pozalar — tana oʻqlarida (radian). X: +oyoq/qoʻl orqaga, tana oldinga egiladi, tizza bukiladi;
   Y: tananing burilishi (+ oʻng yelka oldinga); Z: yon tomonga */
const BLADE = -0.5;   // boks turishi: chap yelka raqib tomonga (ortodoks)
const POSE = {
  guard: { Spine: [0.12, 0, 0], Spine1: [0.04, 0.16, 0], Spine2: [0.02, 0.14, 0], Neck: [0.08, 0.14, 0], Head: [0.04, 0.08, 0],
    LeftUpLeg: [-0.32, 0, 0.1], LeftLeg: [0.38, 0, 0], LeftFoot: [-0.06, 0, 0],
    RightUpLeg: [0.22, 0, -0.1], RightLeg: [0.5, 0, 0], RightFoot: [-0.34, 0, 0] },
  stand: {},
  // nokautda yiqilgan holat: qoʻllar yonga yoyilgan, tizzalar biroz bukilgan
  down: { Spine: [0.02, 0, 0], Spine1: [0.08, 0.08, 0], Spine2: [0.06, 0, 0], Neck: [0.3, 0.45, 0], Head: [0.12, 0.25, 0.05],
    RightArm: [0.3, -0.25, -0.65], LeftArm: [0.22, -0.1, 0.85], RightForeArm: [0, 0, 0], LeftForeArm: [0, 0, 0.6], RightHand: [0, 0, 0], LeftHand: [0, 0, 0],
    LeftUpLeg: [-0.3, 0, 0.12], LeftLeg: [0.6, 0, 0], RightUpLeg: [0.02, 0, -0.1], RightLeg: [0.06, 0, 0], LeftFoot: [0.2, 0, 0], RightFoot: [0.5, 0, 0] }
};
/* Qoʻlqoplarning turish holatidagi oʻrni (yuzga qarab turgan tizimda: +Z — raqib tomoni, +X — bokschining chap tomoni) */
const GUARD = { Left: V(0.1, 1.4, 0.3), Right: V(-0.07, 1.45, 0.15) };
const POLE = { Left: V(0.45, -1, -0.25), Right: V(-0.55, -1, -0.3) };
const COVER = { Left: V(0.075, 1.53, 0.2), Right: V(-0.075, 1.53, 0.2) };
/* Zarbalar: qaysi qoʻl, bosqichlar davomiyligi (tayyorlanish, uzatish, ushlab turish, qaytish), tana burilishi */
const PUNCH = {
  jab: { hand: 'Left', wu: 0.04, st: 0.11, ho: 0.035, bk: 0.16, yaw: -0.14, hip: -0.05, lean: 0.1 },
  cross: { hand: 'Right', wu: 0.06, st: 0.13, ho: 0.04, bk: 0.19, yaw: 0.36, hip: 0.3, lean: 0.14 },
  hook: { hand: 'Left', wu: 0.08, st: 0.15, ho: 0.04, bk: 0.2, yaw: -0.42, hip: -0.15, lean: 0.08 },
  upper: { hand: 'Right', wu: 0.1, st: 0.14, ho: 0.04, bk: 0.2, yaw: 0.28, hip: 0.18, lean: -0.04 }
};

function addPose(dst, src, k = 1) {
  for (const key in src) {
    const s = src[key], d = dst[key] || (dst[key] = [0, 0, 0]);
    d[0] += s[0] * k; d[1] += s[1] * k; d[2] += s[2] * k;
  }
  return dst;
}
const bez = (out, a, c, b, t) => out.set(
  (1 - t) * (1 - t) * a.x + 2 * (1 - t) * t * c.x + t * t * b.x,
  (1 - t) * (1 - t) * a.y + 2 * (1 - t) * t * c.y + t * t * b.y,
  (1 - t) * (1 - t) * a.z + 2 * (1 - t) * t * c.z + t * t * b.z);

class Boxer {
  constructor(gltf, clips, look, idx) {
    this.idx = idx; this.look = look;
    this.root = new THREE.Group();    // joylashuv va raqibga qarash yoʻnalishi (+Z raqibga)
    this.pivot = new THREE.Group();   // nokautda bel atrofida yiqilish
    this.body = new THREE.Group();    // boks turishidagi yonlama burilish
    this.pivot.position.y = 0.95; this.body.position.y = -0.95;
    this.root.add(this.pivot); this.pivot.add(this.body);
    this.base = V(); this.yaw = 0; this.yawT = 0; this.step = 0; this.hop = 0;
    this.blade = BLADE; this.lockY = 0; this.lock = true;
    this.cur = {}; this.rate = 20;
    this.expr = {}; this.exprT = {}; this.faces = [];
    this.mode = 'stand'; this.act = null; this.react = null; this.queue = [];
    this.ikW = 0; this.ikWT = 0;
    this.tgt = { Left: V().copy(GUARD.Left), Right: V().copy(GUARD.Right) };
    this.pole = { Left: V().copy(POLE.Left), Right: V().copy(POLE.Right) };
    this.ph = Math.random() * 10; this.t = 0;
    this._q = new THREE.Quaternion(); this._q2 = new THREE.Quaternion(); this._q3 = new THREE.Quaternion(); this._e = new THREE.Euler();
    this._v = [V(), V(), V(), V(), V(), V(), V(), V()];
    this.bones = {};
    this.model = cloneSkinned(gltf.scene);
    this.model.traverse(o => {
      if (!o.isMesh) return;
      o.castShadow = true; o.receiveShadow = true; o.frustumCulled = false;
      o.material = o.material.clone(); dress(o.material, look); o.material.envMapIntensity = 0.55;
      if (o.material.name === 'Wolf3D_Body') this.legMesh = o;
      if (o.morphTargetDictionary && 'viseme_aa' in o.morphTargetDictionary) this.faces.push(o);
    });
    this.body.add(this.model);
    for (const k of BONES) this.bones[k] = this.model.getObjectByName(k);
    this.root.updateMatrixWorld(true);
    const inv = this.model.getWorldQuaternion(new THREE.Quaternion()).invert();
    this.rest = {}; this.restW = {}; this.restWi = {};
    for (const k of BONES) {
      const b = this.bones[k]; if (!b) continue;
      this.rest[k] = b.quaternion.clone();
      this.restW[k] = inv.clone().multiply(b.getWorldQuaternion(new THREE.Quaternion()));
      this.restWi[k] = this.restW[k].clone().invert();
    }
    // qoʻl boʻgʻinlari uzunligi (metr)
    const wp = n => this.bones[n].getWorldPosition(V());
    this.lenA = wp('LeftArm').distanceTo(wp('LeftForeArm'));
    this.lenF = wp('LeftForeArm').distanceTo(wp('LeftHand'));
    this.footY = wp('LeftFoot').y; this.toeY = this.bones.LeftToeBase ? wp('LeftToeBase').y : 0.04;
    // qoʻlqoplar: kaft suyagiga biriktiriladi, barmoqlar qoʻlqop ichiga yigʻiladi
    this.gloves = {};
    for (const s of ['Left', 'Right']) {
      const hand = this.bones[s + 'Hand'], mid = this.model.getObjectByName(s + 'HandMiddle1');
      const gl = makeGlove(look.glove);
      const dW = mid.getWorldPosition(V()).sub(hand.getWorldPosition(V())).length();
      const dL = mid.position.clone();
      gl.quaternion.setFromUnitVectors(V(0, 1, 0), dL.clone().normalize());
      gl.scale.setScalar(dL.length() / dW);
      const th = gl.getObjectByName('thumb'); if (s === 'Left') th.position.z *= 1; // bosh barmoq kaft tomonda
      hand.add(gl); this.gloves[s] = gl;
      for (const f of FINGERS) { const b = this.model.getObjectByName(s + 'Hand' + f); if (b) b.scale.setScalar(f === 'Thumb1' ? 0.3 : 0.45); }
    }
    this.gloveOff = 0.09;   // qoʻlqop markazi bilakdan shuncha oldinda
    this.mixer = new THREE.AnimationMixer(this.model);
    this.actions = {};
    for (const [name, clip] of Object.entries(clips)) {
      const a = this.mixer.clipAction(clip);
      if (ONE_SHOT.includes(name)) { a.setLoop(THREE.LoopOnce, 1); a.clampWhenFinished = true; }
      this.actions[name] = a;
    }
    this.current = null;
    if (this.legMesh) addBoots(this.legMesh, look);
    this.model.traverse(o => { if (o.isSkinnedMesh && o.material.name === 'Wolf3D_Outfit_Bottom') paintTrunks(o, look); });
  }

  /* ---------- mocap animatsiyalar ---------- */
  play(name, fade = 0.35, ts = 1) {
    const next = this.actions[name]; if (!next) return;
    if (this.current === name) { next.setEffectiveTimeScale(ts); return; }
    next.reset(); next.setEffectiveTimeScale(ts); next.setEffectiveWeight(1); next.play();
    const prev = this.current && this.actions[this.current];
    if (prev) prev.crossFadeTo(next, fade, false); else next.fadeIn(fade);
    this.current = name;
  }
  /* ---------- holatlar ---------- */
  place(pos, yaw) { this.base.copy(pos); this.yaw = this.yawT = yaw; this.root.position.copy(pos); this.root.rotation.y = yaw; }
  guard() { this.mode = 'guard'; this.ikWT = 1; this.play('idle'); this.face(''); }
  /* Yangi jang uchun dastlabki holat */
  reset() { this.act = null; this.react = null; this.queue.length = 0; this.koStep = undefined; this.step = 0; this.cur = {}; this.face(''); this.pivot.rotation.x = 0; this.pivot.position.y = 0.95; }
  stand(yaw) { this.mode = 'stand'; this.ikWT = 0; if (yaw !== undefined) this.yawT = yaw; this.play('idle'); }
  walkTo(p, onDone, speed = 1.05) { this.mode = 'walk'; this.ikWT = 0; this.walk = { to: p.clone(), onDone, speed }; this.play('walk', 0.3); this.act = null; this.queue.length = 0; }
  win(clip) { this.mode = 'win'; this.ikWT = 0; this.act = null; this.react = null; this.play(clip || 'hooray', 0.4); this.face('shout'); }
  lose() { this.mode = 'lose'; this.ikWT = 0; this.act = null; this.play('upset', 0.5); this.face('sad'); }
  face(kind) {
    this.shout = kind === 'shout';
    this.exprT = kind === 'shout' ? { viseme_aa: 1 } : kind === 'sad' ? { viseme_U: 0.5, viseme_PP: 0.25 } : kind === 'pain' ? { viseme_O: 0.75 } : {};
  }
  busy() { return !!this.act || this.queue.length > 0; }
  /* Zarba: landed — tegadi; aks holda raqib qoʻlqoplari bilan toʻsadi. onHit — tegish paytida chaqiriladi */
  punch(type, landed, onHit) {
    const req = { type, landed, onHit };
    if (this.act || this.mode !== 'guard') this.queue.push(req); else this.startPunch(req);
  }
  startPunch(r) {
    const P = PUNCH[r.type];
    if (this.react && this.react.kind === 'hit') this.react.dur = Math.min(this.react.dur, this.react.t + 0.08);
    this.act = { ...r, P, t: 0, hit: false, contact: P.wu + P.st, dur: P.wu + P.st + P.ho + P.bk, from: this.tgt[P.hand].clone() };
    if (!r.landed && this.opp) this.opp.cover(this.act.contact + 0.28);
  }
  cover(hold) { if (this.mode !== 'guard') return; if (!this.react || this.react.kind !== 'ko') this.react = { kind: 'cover', t: 0, dur: hold + 0.2, hold }; }
  blocked() { if (this.react && this.react.kind === 'cover') this.react.push = 1; }
  hit(type, fatal) {
    if (fatal) { this.react = { kind: 'ko', t: 0, type }; this.mode = 'ko'; this.ikWT = 0; this.act = null; this.queue.length = 0; this.face('pain'); return; }
    this.react = { kind: 'hit', t: 0, dur: 0.4, type, side: Math.random() < 0.5 ? 1 : -1 };
    this.face('pain'); clearTimeout(this._ft); this._ft = setTimeout(() => { if (this.mode === 'guard') this.face(''); }, 380);
  }
  /* ---------- dunyo nuqtalari ---------- */
  facePoint(out) {   // yuz markazi (zarba nishoni)
    const h = this.bones.Head; h.getWorldPosition(out);
    const f = this._v[7].set(Math.sin(this.root.rotation.y), 0, Math.cos(this.root.rotation.y));
    return out.addScaledVector(f, 0.1).add(V(0, 0.07, 0));
  }
  glovePoint(side, out) { return this.gloves[side].localToWorld(out.set(0, 0.09, 0)); }
  toLocal(p) { return this.root.worldToLocal(p); }

  /* ---------- har kadrda yangilash ---------- */
  update(dt) {
    this.t += dt;
    this.mixer.update(dt);
    const pose = {}; let step = 0, hop = 0, blade = BLADE, lean = 0;
    const L = this.tgt.Left, R = this.tgt.Right, PL = this.pole.Left, PR = this.pole.Right;
    // standart: qoʻlqoplar turish holatida
    L.copy(GUARD.Left); R.copy(GUARD.Right); PL.copy(POLE.Left); PR.copy(POLE.Right);
    if (this.mode === 'guard') {
      addPose(pose, POSE.guard);
      // yengil sakrash va tebranish (bokschilar joyida turmaydi)
      const w = this.t * 5.4 + this.ph;
      hop = 0.014 * Math.abs(Math.sin(w));
      addPose(pose, { Spine: [0, 0, 0.035 * Math.sin(w * 0.5)], LeftLeg: [0.06 * Math.sin(w), 0, 0], RightLeg: [0.06 * Math.sin(w), 0, 0], Neck: [0, 0.05 * Math.sin(this.t * 0.9 + this.ph), 0] });
      L.y += 0.015 * Math.sin(w * 0.5); L.z += 0.02 * Math.sin(this.t * 2.1 + this.ph); R.y += 0.012 * Math.cos(w * 0.5);
    } else if (this.mode === 'walk') {
      const wk = this.walk, d = this._v[0].copy(wk.to).sub(this.base); d.y = 0;
      const dist = d.length();
      if (dist < 0.04) { this.base.copy(wk.to); this.mode = 'stand'; this.play('idle'); const cb = wk.onDone; this.walk = null; if (cb) cb(); }
      else { this.base.addScaledVector(d.normalize(), Math.min(dist, wk.speed * dt)); this.yawT = Math.atan2(d.x, d.z); }
      blade = 0;
    } else if (this.mode === 'stand' || this.mode === 'win' || this.mode === 'lose') blade = 0;

    // navbatdagi zarba
    if (!this.act && this.queue.length && this.mode === 'guard') this.startPunch(this.queue.shift());
    // zarba
    const a = this.act;
    if (a && this.mode === 'guard') {
      a.t += dt;
      const P = a.P, hand = P.hand, T = this.tgt[hand], t = a.t;
      // nishon: raqibning yuzi yoki (toʻsilsa) raqibning qoʻlqoplari
      const tgtW = this._v[1];
      if (a.landed) this.opp.facePoint(tgtW);
      else { this.opp.glovePoint('Left', tgtW); this.opp.glovePoint('Right', this._v[2]); tgtW.add(this._v[2]).multiplyScalar(0.5); }
      const imp = this.toLocal(tgtW);
      imp.z -= a.landed ? 0.02 : 0.11;
      if (a.landed && a.type === 'hook') { imp.x += 0.07; imp.z -= 0.03; }
      if (a.landed && a.type === 'upper') imp.y -= 0.07;
      // yetib borish uchun kerakli qadam
      const sh = this._v[3].copy(this.bones[hand + 'Arm'].getWorldPosition(this._v[3])); this.toLocal(sh);
      const reachK = a.type === 'hook' ? 0.74 : a.type === 'upper' ? 0.72 : 0.93;
      const need = clamp(sh.distanceTo(imp) - (this.lenA + this.lenF + this.gloveOff) * reachK + 0.05, 0, 0.45);
      a.need = a.need === undefined ? need : lerp(a.need, need, 0.3);
      const g0 = GUARD[hand], c = this._v[4];
      let k = 0;   // zarbaning kuchi 0..1 (tana burilishi uchun)
      if (t < P.wu) {           // tayyorlanish
        const u = easeInOut(t / P.wu); k = -0.25 * u;
        if (a.type === 'upper') T.copy(g0).add(V(0, -0.14 * u, -0.02 * u));
        else if (a.type === 'hook') T.copy(g0).add(V(0.1 * u, 0, -0.05 * u));
        else T.copy(g0).add(V(0, 0, -0.03 * u));
      } else if (t < a.contact) {   // uzatish
        const u = (t - P.wu) / P.st; k = easeOut(u);
        if (a.type === 'hook') { const s0 = c.copy(g0).add(V(0.1, 0, -0.05)); bez(T, s0, V(imp.x + 0.42, imp.y + 0.02, imp.z - 0.1), V(imp.x - 0.02, imp.y, imp.z + 0.02), easeOut(u)); }
        else if (a.type === 'upper') { const s0 = c.copy(g0).add(V(0, -0.14, -0.02)); bez(T, s0, V(imp.x - 0.02, imp.y - 0.34, imp.z - 0.08), V(imp.x, imp.y - 0.06, imp.z), easeOut(u)); }
        else T.lerpVectors(g0, imp, easeOut(u));
        if (!a.wh && u > 0.1) { a.wh = true; if (this.onWhoosh) this.onWhoosh(); }
      } else if (t < a.contact + P.ho) {   // tegdi — biroz ushlab turadi
        k = 1;
        T.copy(imp); if (a.type === 'upper') T.y -= 0.06;
        if (!a.hit) { a.hit = true; if (a.onHit) a.onHit(); }
      } else {                         // qaytish
        const u = easeInOut((t - a.contact - P.ho) / P.bk); k = 1 - u;
        const e = this._v[5].copy(imp); if (a.type === 'upper') e.y -= 0.06;
        T.lerpVectors(e, g0, u);
      }
      if (a.type === 'hook') this.pole[hand].set(1, 0.15, -0.35);
      if (a.type === 'upper') this.pole[hand].set(-0.25, -1, -0.7);
      const kk = Math.max(0, k);
      step += a.need * kk + (k < 0 ? k * 0.08 : 0);
      blade += P.hip * kk;
      addPose(pose, { Spine1: [P.lean * 0.5 * kk, P.yaw * 0.5 * kk, 0], Spine2: [P.lean * 0.5 * kk, P.yaw * 0.5 * kk, 0], Neck: [0, -P.yaw * 0.45 * kk, 0] });
      if (a.type === 'upper') addPose(pose, { LeftLeg: [0.25 * Math.max(0, -k * 4), 0, 0], RightLeg: [0.25 * Math.max(0, -k * 4), 0, 0] });
      // ikkinchi qoʻl yuzni himoya qiladi
      const other = hand === 'Left' ? 'Right' : 'Left';
      this.tgt[other].lerp(COVER[other], 0.6 * kk);
      if (t >= a.dur) { this.act = null; if (this.queue.length) this.startPunch(this.queue.shift()); }
    }
    // himoya / zarba olish / nokaut
    const r = this.react;
    if (r) {
      r.t += dt;
      if (r.kind === 'cover') {
        const u = smooth(0, 0.1, r.t) * (1 - smooth(r.hold, r.dur, r.t));
        L.lerp(COVER.Left, u); R.lerp(COVER.Right, u);
        PL.lerp(V(0.2, -1, 0), u); PR.lerp(V(-0.2, -1, 0), u);
        addPose(pose, { Spine: [0.14 * u, 0, 0], Neck: [0.12 * u, 0, 0], LeftLeg: [0.1 * u, 0, 0], RightLeg: [0.1 * u, 0, 0] });
        if (r.push) { r.push = Math.max(0, r.push - dt * 5); step -= 0.06 * r.push; L.z -= 0.05 * r.push; R.z -= 0.05 * r.push; }
        if (r.t > r.dur) this.react = null;
      } else if (r.kind === 'hit') {
        const u = r.t < 0.06 ? easeOut(r.t / 0.06) : 1 - easeOut((r.t - 0.06) / (r.dur - 0.06));
        const tp = r.type;
        if (tp === 'hook') addPose(pose, { Neck: [-0.1 * u, -0.55 * u, 0.25 * u], Head: [0, -0.3 * u, 0.15 * u], Spine2: [-0.05 * u, -0.2 * u, 0.12 * u] });
        else if (tp === 'upper') addPose(pose, { Neck: [-0.55 * u, 0, 0], Head: [-0.3 * u, 0, 0], Spine: [-0.15 * u, 0, 0] });
        else addPose(pose, { Neck: [-0.38 * u, 0.12 * r.side * u, 0], Head: [-0.22 * u, 0, 0], Spine: [-0.14 * u, 0, 0], Spine2: [-0.06 * u, 0.1 * r.side * u, 0] });
        step -= 0.1 * u;
        L.add(V(0.1 * u, -0.12 * u, -0.06 * u)); R.add(V(-0.1 * u, -0.12 * u, -0.06 * u));
        if (r.t > r.dur) this.react = null;
      } else if (r.kind === 'ko') {
        // 1) chayqalib orqaga ketadi, 2) tizzalari boʻshashadi, 3) chalqanchasiga yiqiladi
        const t = r.t;
        const s1 = easeOut(t / 0.3), s2 = smooth(0.25, 0.6, t), s3 = easeIn(clamp((t - 0.45) / 0.55, 0, 1));
        addPose(pose, { Neck: [-0.5 * s1, 0.3 * s1, 0.2 * s1], Head: [-0.3 * s1, 0, 0], Spine: [-0.25 * s1 + 0.3 * s2, 0, 0] });
        addPose(pose, POSE.guard, 1 - s2);
        addPose(pose, { LeftUpLeg: [-0.6 * s2, 0, 0], RightUpLeg: [-0.4 * s2, 0, 0], LeftLeg: [1.0 * s2, 0, 0], RightLeg: [0.8 * s2, 0, 0] }, 1 - s3);
        addPose(pose, POSE.down, s3);
        step -= 0.35 * s1 + 0.25 * s2;
        blade = lerp(BLADE, 0, s2);
        // yerga tegish: biroz sakrab, keyin tinchlanadi
        const bounce = t > 1.0 ? 0.08 * Math.exp(-(t - 1.0) * 9) * Math.abs(Math.sin((t - 1.0) * 16)) : 0;
        this.pivot.rotation.x = -1.57 * s3 + bounce * 0.4;
        this.pivot.position.y = lerp(0.95 - 0.2 * s2, 0.1, s3) + bounce;
        this.lock = s2 < 0.2;
        this.koStep = step;
      }
    }
    if (this.mode === 'ko') step = this.koStep !== undefined ? this.koStep : step;
    if (this.mode !== 'ko') { this.pivot.rotation.x = 0; this.pivot.position.y = 0.95; this.lock = true; }

    // joylashuv
    this.yaw = lerpAngle(this.yaw, this.yawT, 1 - Math.exp(-6 * dt));
    this.step = lerp(this.step, step, 1 - Math.exp(-22 * dt));
    this.hop = lerp(this.hop, hop, 1 - Math.exp(-20 * dt));
    this.blade = lerp(this.blade, blade, 1 - Math.exp(-10 * dt));
    this.root.rotation.y = this.yaw;
    this.root.position.set(this.base.x + Math.sin(this.yaw) * this.step, this.base.y + this.hop, this.base.z + Math.cos(this.yaw) * this.step);
    this.body.rotation.y = this.blade;

    // tana pozasi (oyoqlar, bel, boʻyin)
    this.applyPose(pose, dt);
    // oyoqlar polga tegib tursin
    this.body.position.y = -0.95 + this.lockY;
    this.root.updateMatrixWorld(true);
    if (this.lock && this.mode !== 'walk') {
      const fy = Math.min(this.bones.LeftFoot.getWorldPosition(this._v[0]).y - this.footY, this.bones.RightFoot.getWorldPosition(this._v[0]).y - this.footY,
        this.bones.LeftToeBase.getWorldPosition(this._v[0]).y - this.toeY, this.bones.RightToeBase.getWorldPosition(this._v[0]).y - this.toeY) - this.root.position.y;
      this.lockY -= fy; this.lockY = clamp(this.lockY, -0.4, 0.1);
      this.body.position.y = -0.95 + this.lockY;
      this.root.updateMatrixWorld(true);
    } else if (this.mode === 'walk') { this.lockY *= 1 - Math.min(1, dt * 6); this.body.position.y = -0.95 + this.lockY; this.root.updateMatrixWorld(true); }

    // qoʻllar: IK
    this.ikW += (this.ikWT - this.ikW) * (1 - Math.exp(-8 * dt));
    if (this.ikW > 0.002) { this.solveArm('Left', L, PL, this.ikW); this.solveArm('Right', R, PR, this.ikW); }
    this.updateFace(dt);
  }
  applyPose(pose, dt) {
    const k = 1 - Math.exp(-this.rate * dt);
    for (const key of new Set([...Object.keys(this.cur), ...Object.keys(pose)])) {
      const b = this.bones[key]; if (!b) continue;
      const c = this.cur[key] || (this.cur[key] = { x: 0, y: 0, z: 0, w: 0 });
      const t = pose[key];
      if (t) { c.x += (t[0] - c.x) * k; c.y += (t[1] - c.y) * k; c.z += (t[2] - c.z) * k; c.w += (1 - c.w) * k; }
      else { c.w -= c.w * k; if (c.w < 0.003) { delete this.cur[key]; continue; } }
      this._e.set(c.x, c.y, c.z); this._q.setFromEuler(this._e);
      this._q2.copy(this.restWi[key]).multiply(this._q).multiply(this.restW[key]);
      this._q.copy(this.rest[key]).multiply(this._q2);
      b.quaternion.slerp(this._q, c.w);
    }
  }
  /* Ikki boʻgʻinli IK: yelka S, tirsak E, qoʻlqop markazi T. Tirsak "pole" yoʻnalishi tomonga bukiladi */
  solveArm(side, tLocal, pLocal, w) {
    const A = this.bones[side + 'Arm'], F = this.bones[side + 'ForeArm'], H = this.bones[side + 'Hand'];
    const [S, T, P, E, n, m, cur] = this._v;
    const qa = this._q3.copy(A.quaternion), qf = F.quaternion.clone();
    A.quaternion.copy(this.rest[side + 'Arm']); F.quaternion.copy(this.rest[side + 'ForeArm']); H.quaternion.copy(this.rest[side + 'Hand']);
    A.updateMatrixWorld(true);
    A.getWorldPosition(S);
    T.copy(tLocal); this.root.localToWorld(T);
    P.copy(pLocal).transformDirection(this.root.matrixWorld);
    const a = this.lenA, b = this.lenF + this.gloveOff;
    n.copy(T).sub(S); let d = n.length(); n.divideScalar(d || 1);
    d = clamp(d, Math.abs(a - b) + 0.02, (a + b) * 0.995);
    const cosA = clamp((a * a + d * d - b * b) / (2 * a * d), -1, 1), sinA = Math.sqrt(1 - cosA * cosA);
    m.copy(P).addScaledVector(n, -P.dot(n)); if (m.lengthSq() < 1e-6) m.set(0, -1, 0); m.normalize();
    E.copy(S).addScaledVector(n, a * cosA).addScaledVector(m, a * sinA);
    T.copy(S).addScaledVector(n, d);
    // yelka suyagini tirsak tomonga buramiz
    this.aim(A, F.getWorldPosition(cur).sub(S), E.clone().sub(S));
    A.updateMatrixWorld(true);
    // bilak suyagini qoʻlqop nuqtasi tomonga buramiz
    const fe = F.getWorldPosition(cur.clone());
    this.aim(F, H.getWorldPosition(cur).sub(fe), T.clone().sub(E));
    if (w < 0.999) { A.quaternion.copy(qa.slerp(A.quaternion.clone(), w)); F.quaternion.copy(qf.slerp(F.quaternion.clone(), w)); }
    A.updateMatrixWorld(true);
  }
  aim(bone, from, to) {
    const dq = this._q.setFromUnitVectors(from.normalize(), to.normalize());
    const wq = bone.getWorldQuaternion(this._q2);
    const nw = dq.multiply(wq);
    const pq = bone.parent.getWorldQuaternion(new THREE.Quaternion()).invert();
    bone.quaternion.copy(pq.multiply(nw));
  }
  updateFace(dt) {
    const km = 1 - Math.exp(-10 * dt);
    for (const key of new Set([...Object.keys(this.expr), ...Object.keys(this.exprT)])) {
      let tv = this.exprT[key] || 0;
      if (this.shout && key === 'viseme_aa') tv *= 0.7 + 0.3 * Math.sin(this.t * 7);
      this.expr[key] = (this.expr[key] || 0) + (tv - (this.expr[key] || 0)) * km;
    }
    for (const f of this.faces) {
      const d = f.morphTargetDictionary;
      for (const key in this.expr) if (key in d) f.morphTargetInfluences[d[key]] = this.expr[key];
    }
  }
}

/* =====================================================================
   6. 3D sahna: boks zali, ring, yorugʻlik, tomoshabinlar, kamera
   ===================================================================== */
const RING = 3.0;                 // arqonlar ichidagi maydonning yarim kengligi (m)
const CORNER = [V(-2.45, 0, -2.45), V(2.45, 0, -2.45)];   // qizil va koʻk burchaklar
const GAP = 1.04;                  // jangda bokschilar orasidagi masofa

/* Sifat darajalari: piksel byudjeti (bir kadrda chiziladigan nuqtalar soni), soyalar, tomoshabinlar zichligi */
const QUALITY = {
  high: { label: 'Yuqori', budget: 2.6e6, dpr: 2, shadows: true, shadowSize: 2048, crowd: 1 },
  mid: { label: 'Oʻrta', budget: 1.4e6, dpr: 1.5, shadows: true, shadowSize: 1024, crowd: 0.7 },
  low: { label: 'Past', budget: 0.75e6, dpr: 1, shadows: false, shadowSize: 1024, crowd: 0.45 }
};
const QORDER = ['high', 'mid', 'low'];

class Arena {
  constructor(el, canvas) {
    this.el = el; this.canvas = canvas;
    this.ok = false; this.ready = false; this.time = 0; this.frameNo = 0;
    this.clock = new THREE.Clock(); this.excite = 0; this.boxers = [];
    this.center = V(); this.ang = 0; this.angT = 0; this.shot = 'fight'; this.shake = 0; this.sfx = null;
    this.small = Math.min(innerWidth, innerHeight) < 600;
    this.view = { left: 0, right: 0, top: 0, bottom: 0 };   // ekranning panellar bilan yopilgan qismi (ulush)
  }
  init() {
    let r;
    try { r = new THREE.WebGLRenderer({ canvas: this.canvas, antialias: true, powerPreference: 'high-performance' }); }
    catch (e) { console.warn('WebGL mavjud emas', e); return false; }
    this.r = r;
    r.outputColorSpace = THREE.SRGBColorSpace;
    r.toneMapping = THREE.ACESFilmicToneMapping; r.toneMappingExposure = 1.0;
    r.shadowMap.enabled = true; r.shadowMap.type = THREE.PCFSoftShadowMap;
    const s = this.scene = new THREE.Scene();
    s.background = new THREE.Color(0x05070d);
    s.fog = new THREE.FogExp2(0x070a14, 0.045);
    const pm = new THREE.PMREMGenerator(r);
    s.environment = pm.fromScene(new RoomEnvironment(), 0.04).texture;
    this.cam = new THREE.PerspectiveCamera(36, 1.6, 0.1, 200);
    this.cv = { pos: V(0, 2.4, 9), look: V(0, 1.2, 0) };
    this.buildLights(); this.buildRing(); this.buildHall(); this.buildCrowd();
    let saved = 'auto';
    try { saved = localStorage.getItem('mb3d-quality') || 'auto'; } catch (e) { /* */ }
    this.setQuality(QUALITY[saved] || saved === 'auto' ? saved : 'auto');
    this.startLevel = this.level;
    new ResizeObserver(() => this.resize()).observe(this.el);
    r.setAnimationLoop(() => this.frame());
    this.ok = true;
    return true;
  }
  /* ---------- sifat va tezlik ---------- */
  setQuality(mode) {
    this.mode = mode;
    if (mode === 'auto') {
      const px = innerWidth * innerHeight * Math.pow(devicePixelRatio || 1, 2);
      this.level = px > 3.5e6 ? 'mid' : 'high';
    } else this.level = mode;
    this.scale = 1; this.good = 0; this.applyLevel();
  }
  applyLevel() {
    if (!this.r) return;
    const Q = QUALITY[this.level];
    if (this.key) {
      this.key.castShadow = Q.shadows;
      const sh = this.key.shadow;
      if (sh.mapSize.x !== Q.shadowSize) { sh.mapSize.set(Q.shadowSize, Q.shadowSize); if (sh.map) { sh.map.dispose(); sh.map = null; } }
    }
    if (this.crowdB) { const n = Math.floor(this.seats.length * Q.crowd); this.crowdB.count = n; this.crowdH.count = n; }
    this.resize();
  }
  monitor(raw) {
    if (!this.ready || document.hidden || raw > 1) return;
    this.fpsT = (this.fpsT || 0) + raw; this.fpsN = (this.fpsN || 0) + 1;
    if (this.fpsT < 2) return;
    const fps = this.fpsN / this.fpsT; this.fps = fps; this.fpsT = 0; this.fpsN = 0;
    if (this.mode !== 'auto') return;
    const i = QORDER.indexOf(this.level);
    if (fps < 40) {
      this.good = 0;
      if (this.scale > 0.75) { this.scale = Math.max(0.75, this.scale * 0.85); this.resize(); }
      else if (i < QORDER.length - 1) { this.level = QORDER[i + 1]; this.scale = 1; this.applyLevel(); }
      else if (this.scale > 0.5) { this.scale = Math.max(0.5, this.scale * 0.85); this.resize(); }
    } else if (fps > 56) {
      if (++this.good >= 4) {
        this.good = 0;
        if (this.scale < 1) { this.scale = Math.min(1, this.scale * 1.12); this.resize(); }
        else if (i > 0 && this.level !== this.startLevel) { this.level = QORDER[i - 1]; this.applyLevel(); }
      }
    } else this.good = 0;
  }
  resize() {
    const w = this.el.clientWidth, h = this.el.clientHeight;
    if (!w || !h || !this.r) return;
    const Q = QUALITY[this.level || 'high'];
    const pr = Math.max(0.35, Math.min(devicePixelRatio || 1, Q.dpr, Math.sqrt(Q.budget / (w * h))) * (this.scale || 1));
    this.r.setPixelRatio(pr); this.r.setSize(w, h, false);
    this.W = w; this.H = h;
    this.frameView();
  }
  /* Panellar ekranning bir qismini yopadi: koʻrinadigan oraliq markazi kamera markaziga toʻgʻri kelsin */
  setView(v) { Object.assign(this.view, v); this.frameView(); }
  frameView() {
    const { W: w, H: h } = this; if (!w) return;
    const v = this.view, vw = w * (1 - v.left - v.right), vh = h * (1 - v.top - v.bottom);
    this.cam.aspect = w / h;
    // koʻrinadigan qism markazga siljiydi (view offset)
    const cx = (v.left - v.right) / 2 * w, cy = (v.top - v.bottom) / 2 * h;
    this.cam.setViewOffset(w, h, -cx, -cy, w, h);
    this.visAspect = vw / vh; this.visFrac = vh / h; this.visW = vw / w;
    this.cam.updateProjectionMatrix();
  }

  /* ---------- yorugʻlik ---------- */
  buildLights() {
    const s = this.scene;
    s.add(new THREE.HemisphereLight(0x8fa4d8, 0x10131c, 0.35));
    // ring ustidagi asosiy projektor (soya tushiradi)
    const key = this.key = new THREE.SpotLight(0xfff3e2, 260, 26, 0.62, 0.45, 1.6);
    key.position.set(0.6, 9.5, 2.2); key.target.position.set(0, 0, 0);
    key.castShadow = true; key.shadow.mapSize.set(2048, 2048); key.shadow.bias = -0.0002; key.shadow.normalBias = 0.02;
    key.shadow.camera.near = 3; key.shadow.camera.far = 16;
    s.add(key, key.target);
    // yon va orqa yorugʻliklar: yuz va qoʻlqoplarda yaltirash
    const fill = new THREE.DirectionalLight(0xbfd2ff, 0.65); fill.position.set(-6, 5, 8); s.add(fill);
    const rimL = new THREE.SpotLight(0xffd6a8, 70, 22, 0.5, 0.6, 1.5); rimL.position.set(-7, 7, -6); rimL.target.position.set(0, 1.2, 0); s.add(rimL, rimL.target);
    const rimR = new THREE.SpotLight(0xa8c4ff, 70, 22, 0.5, 0.6, 1.5); rimR.position.set(7, 7, -6); rimR.target.position.set(0, 1.2, 0); s.add(rimR, rimR.target);
    const front = new THREE.SpotLight(0xffffff, 55, 20, 0.45, 0.7, 1.5); front.position.set(0, 5, 9); front.target.position.set(0, 1.3, 0); s.add(front, front.target);
  }
  /* ---------- ring ---------- */
  buildRing() {
    const s = this.scene, H = 1.0, A = RING + 0.55;
    const mat = matTexture(); mat.anisotropy = this.r.capabilities.getMaxAnisotropy();
    if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { mat.userData.redraw(); this.apronTex && this.apronTex.userData.redraw(); });
    const floor = new THREE.Mesh(new THREE.BoxGeometry(2 * A, 0.12, 2 * A), [
      new THREE.MeshStandardMaterial({ color: 0x18376d, roughness: 0.9 }), new THREE.MeshStandardMaterial({ color: 0x18376d, roughness: 0.9 }),
      new THREE.MeshStandardMaterial({ map: mat, roughness: 0.88, envMapIntensity: 0.3 }), new THREE.MeshStandardMaterial({ color: 0x18376d }),
      new THREE.MeshStandardMaterial({ color: 0x18376d, roughness: 0.9 }), new THREE.MeshStandardMaterial({ color: 0x18376d, roughness: 0.9 })]);
    floor.position.y = -0.06; floor.receiveShadow = true; s.add(floor);
    // yubka (apron) — ring ostini yopadi, yozuvli
    const at = this.apronTex = apronTexture(); at.wrapS = THREE.RepeatWrapping;
    const apM = new THREE.MeshStandardMaterial({ map: at, roughness: 0.7, envMapIntensity: 0.3 });
    for (let i = 0; i < 4; i++) {
      const p = new THREE.Mesh(new THREE.PlaneGeometry(2 * A, H - 0.12), apM);
      const a = i * Math.PI / 2; p.position.set(Math.sin(a) * A * 1.001, -0.12 - (H - 0.12) / 2, Math.cos(a) * A * 1.001); p.rotation.y = a; s.add(p);
    }
    // burchak ustunlari va yostiqchalar
    const postM = new THREE.MeshStandardMaterial({ color: 0xb8bfcc, roughness: 0.3, metalness: 0.8 });
    const pads = [0xc8102e, 0x1f56d6, 0xf2f2f2, 0xf2f2f2], P = RING + 0.12;
    [[-P, -P], [P, -P], [-P, P], [P, P]].forEach(([x, z], i) => {
      const post = new THREE.Mesh(new THREE.CylinderGeometry(0.05, 0.05, 1.6, 14), postM); post.position.set(x, 0.8, z); post.castShadow = true; s.add(post);
      const pad = new THREE.Mesh(new THREE.BoxGeometry(0.2, 1.3, 0.2), new THREE.MeshStandardMaterial({ color: pads[i], roughness: 0.45 }));
      pad.position.set(x - Math.sign(x) * 0.06, 0.82, z - Math.sign(z) * 0.06); pad.rotation.y = Math.PI / 4; pad.castShadow = true; s.add(pad);
    });
    // arqonlar (4 qator): oq, burchak tomonida rangli oʻrama
    const ropeM = new THREE.MeshStandardMaterial({ color: 0xf0f0f0, roughness: 0.4, envMapIntensity: 0.6 });
    const ropeR = new THREE.MeshStandardMaterial({ color: 0xc8102e, roughness: 0.45 }), ropeB = new THREE.MeshStandardMaterial({ color: 0x1f56d6, roughness: 0.45 });
    const geos = [];
    for (const y of [0.42, 0.75, 1.08, 1.4]) {
      const c = [[-P, -P], [P, -P], [P, P], [-P, P], [-P, -P]];
      for (let i = 0; i < 4; i++) {
        const a = V(c[i][0], y, c[i][1]), b = V(c[i + 1][0], y, c[i + 1][1]);
        // arqon biroz osilib turadi
        const curve = new THREE.QuadraticBezierCurve3(a, a.clone().add(b).multiplyScalar(0.5).add(V(0, -0.03, 0)), b);
        geos.push(new THREE.TubeGeometry(curve, 24, 0.022, 8, false));
      }
    }
    const ropes = new THREE.Mesh(mergeGeometries(geos), ropeM); ropes.castShadow = true; s.add(ropes);
    for (const y of [0.42, 0.75, 1.08, 1.4]) for (const [x, m] of [[-P, ropeR], [P, ropeB]]) {
      const sl = new THREE.Mesh(new THREE.CylinderGeometry(0.03, 0.03, 0.5, 10), m); sl.rotation.z = Math.PI / 2; sl.position.set(x - Math.sign(x) * 0.35, y, -P); s.add(sl);
      const sl2 = new THREE.Mesh(new THREE.CylinderGeometry(0.03, 0.03, 0.5, 10), m); sl2.rotation.x = Math.PI / 2; sl2.position.set(x, y, -P + 0.35); s.add(sl2);
    }
    // ring atrofidagi pol (zal)
    const fl = new THREE.Mesh(new THREE.PlaneGeometry(80, 80), new THREE.MeshStandardMaterial({ color: 0x0b0e16, roughness: 0.95 }));
    fl.rotation.x = -Math.PI / 2; fl.position.y = -H; fl.receiveShadow = true; s.add(fl);
    // ring zinapoyalari (burchaklarda)
    const stepM = new THREE.MeshStandardMaterial({ color: 0x1b2131, roughness: 0.8 });
    for (const x of [-1, 1]) for (let i = 0; i < 3; i++) {
      const st = new THREE.Mesh(new THREE.BoxGeometry(0.9, 0.33 * (i + 1), 0.35), stepM);
      st.position.set(x * (A - 0.7), -H + 0.165 * (i + 1), A + 0.35 * (3 - i) - 0.17); s.add(st);
    }
  }
  /* ---------- zal: yorugʻlik fermasi, ekranlar, nur konuslari ---------- */
  buildHall() {
    const s = this.scene;
    const truss = new THREE.MeshStandardMaterial({ color: 0x2a2f3a, roughness: 0.5, metalness: 0.7 });
    const lampM = new THREE.MeshBasicMaterial({ color: 0xfff6e0, toneMapped: false });
    const glow = glowTexture();
    const Y = 7.2, T = 4.2;
    const geos = [];
    for (const [a, b] of [[[-T, -T], [T, -T]], [[T, -T], [T, T]], [[T, T], [-T, T]], [[-T, T], [-T, -T]]]) {
      for (const dy of [0, 0.45]) {
        const g = new THREE.CylinderGeometry(0.04, 0.04, 2 * T, 6);
        if (a[1] === b[1]) g.rotateZ(Math.PI / 2).translate(0, Y + dy, a[1]); else g.rotateX(Math.PI / 2).translate(a[0], Y + dy, 0);
        geos.push(g);
      }
    }
    s.add(new THREE.Mesh(mergeGeometries(geos), truss));
    const beamT = beamTexture();
    const beamM = new THREE.MeshBasicMaterial({ map: beamT, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, side: THREE.FrontSide, opacity: 0.07, fog: false });
    for (let i = 0; i < 12; i++) {
      const side = i % 4, k = Math.floor(i / 4) - 1;
      const x = side === 0 ? k * 2.6 : side === 1 ? T : side === 2 ? k * 2.6 : -T, z = side === 0 ? -T : side === 1 ? k * 2.6 : side === 2 ? T : k * 2.6;
      const lamp = new THREE.Mesh(new THREE.CylinderGeometry(0.16, 0.2, 0.3, 12), truss); lamp.position.set(x, Y - 0.2, z); s.add(lamp);
      const face = new THREE.Mesh(new THREE.CircleGeometry(0.15, 16), lampM); face.rotation.x = Math.PI / 2; face.position.set(x, Y - 0.36, z); s.add(face);
      const sp = new THREE.Sprite(new THREE.SpriteMaterial({ map: glow, color: 0xfff1d6, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, fog: false }));
      sp.scale.setScalar(1.6); sp.position.set(x, Y - 0.4, z); s.add(sp);
      // nur konusi ringga qarab yoʻnaltiriladi
      const to = V(x * 0.25, 0, z * 0.25), from = V(x, Y - 0.4, z), len = from.distanceTo(to);
      const cone = new THREE.Mesh(new THREE.CylinderGeometry(0.12, 1.1, len, 20, 1, true), beamM);
      cone.position.copy(from).add(to).multiplyScalar(0.5);
      cone.quaternion.setFromUnitVectors(V(0, -1, 0), to.clone().sub(from).normalize());
      cone.renderOrder = 3; s.add(cone);
    }
    // osma kub ekran (hisob tablosi)
    const cubeM = new THREE.MeshStandardMaterial({ color: 0x0d1220, roughness: 0.5, metalness: 0.4 });
    const cube = new THREE.Mesh(new THREE.BoxGeometry(2.2, 1.2, 2.2), cubeM); cube.position.set(0, 9.6, 0); s.add(cube);
    const scrT = canvasTex(512, 256, (g, w, h) => {
      g.fillStyle = '#0a1430'; g.fillRect(0, 0, w, h);
      g.fillStyle = '#c8102e'; g.fillRect(0, 0, w / 2, 10); g.fillStyle = '#1f56d6'; g.fillRect(w / 2, 0, w / 2, 10);
      g.textAlign = 'center'; g.textBaseline = 'middle'; g.font = `700 110px ${FONT}`; g.fillStyle = '#f2b84b'; g.fillText('MATH BOXING', w / 2, h / 2 + 8);
    });
    const scrM = new THREE.MeshBasicMaterial({ map: scrT, toneMapped: false });
    for (let i = 0; i < 4; i++) { const p = new THREE.Mesh(new THREE.PlaneGeometry(2.0, 1.0), scrM); const a = i * Math.PI / 2; p.position.set(Math.sin(a) * 1.11, 9.6, Math.cos(a) * 1.11); p.rotation.y = a; s.add(p); }
  }
  /* ---------- tomoshabinlar (televizordagidek xira) ---------- */
  buildCrowd() {
    const seats = [];
    const rowsOf = (dist, len, rows, ang) => {
      for (let r = 0; r < rows; r++) {
        const d = dist + r * 0.95, y = -1.0 + 0.2 + r * 0.42;
        for (let a = -len / 2; a < len / 2; a += 0.62) {
          if (Math.random() > (r < 2 ? 0.95 : 0.86)) continue;
          const x = a + rand(-0.1, 0.1), z = d + rand(-0.08, 0.08);
          const c = Math.cos(ang), sn = Math.sin(ang);
          seats.push({ x: x * c + z * sn, y, z: -x * sn + z * c, ph: Math.random(), rot: ang });
        }
      }
    };
    rowsOf(6.0, 16, 12, 0); rowsOf(6.0, 16, 12, Math.PI); rowsOf(6.0, 14, 12, Math.PI / 2); rowsOf(6.0, 14, 12, -Math.PI / 2);
    // stullar tribunasi (pogʻonalar)
    const boxes = [];
    for (const ang of [0, Math.PI, Math.PI / 2, -Math.PI / 2]) for (let r = 0; r < 12; r++) {
      const g = new THREE.BoxGeometry(16 + r * 1.4, 0.2 + r * 0.42, 0.95).translate(0, -1 + (0.2 + r * 0.42) / 2, 6.0 + r * 0.95);
      g.rotateY(ang); boxes.push(g);
    }
    this.scene.add(new THREE.Mesh(mergeGeometries(boxes), new THREE.MeshStandardMaterial({ color: 0x0e121c, roughness: 0.95 })));
    for (let i = seats.length - 1; i > 0; i--) { const j = (Math.random() * (i + 1)) | 0; [seats[i], seats[j]] = [seats[j], seats[i]]; }
    this.seats = seats;
    const n = seats.length;
    const bodyG = new THREE.CylinderGeometry(0.15, 0.19, 0.62, 6).translate(0, 0.31, 0);
    const headG = new THREE.IcosahedronGeometry(0.115, 0).translate(0, 0.76, 0);
    this.crowdB = new THREE.InstancedMesh(bodyG, new THREE.MeshLambertMaterial(), n);
    this.crowdH = new THREE.InstancedMesh(headG, new THREE.MeshLambertMaterial(), n);
    const shirts = ['#c8102e', '#1f56d6', '#e9edf5', '#f2b84b', '#262c3a', '#3fb68b', '#7fb2ff', '#d44f4f'];
    const skins = ['#f1c7a5', '#d9a27f', '#b97c58', '#8a5a3c'];
    const m = new THREE.Matrix4(), c = new THREE.Color(), grey = new THREE.Color(0x4a5060);
    seats.forEach((st, i) => {
      const sc = rand(0.88, 1.1);
      m.makeScale(sc, sc, sc).setPosition(st.x, st.y, st.z);
      this.crowdB.setMatrixAt(i, m); this.crowdH.setMatrixAt(i, m);
      this.crowdB.setColorAt(i, c.set(pick(shirts)).lerp(grey, 0.5).multiplyScalar(rand(0.16, 0.32)));
      this.crowdH.setColorAt(i, c.set(pick(skins)).lerp(grey, 0.3).multiplyScalar(0.32));
    });
    for (const im of [this.crowdB, this.crowdH]) { im.instanceMatrix.setUsage(THREE.DynamicDrawUsage); this.scene.add(im); }
  }
  updateCrowd(dt) {
    this.excite = Math.max(0, this.excite - dt * 0.35);
    if (this.level === 'low' && this.excite < 0.01 && (this.frameNo & 1)) return;
    const A = this.crowdB.instanceMatrix.array, B = this.crowdH.instanceMatrix.array, T = this.time, E = this.excite;
    for (let i = 0, n = this.crowdB.count; i < n; i++) {
      const s = this.seats[i];
      const y = s.y + E * Math.abs(Math.sin(T * (6 + s.ph * 4) + s.ph * 9)) * 0.3 + 0.02 * Math.sin(T * 1.6 + s.ph * 25);
      A[i * 16 + 13] = y; B[i * 16 + 13] = y;
    }
    this.crowdB.instanceMatrix.needsUpdate = true; this.crowdH.instanceMatrix.needsUpdate = true;
  }

  /* ---------- bokschilarni yuklash ---------- */
  async loadBoxers(onProgress) {
    const loader = new GLTFLoader();
    // ba'zi brauzerlarda (iframe) ImageBitmap muammosi boʻladi — oddiy rasm yuklagichdan foydalanamiz
    loader.register(parser => { parser.textureLoader = new THREE.TextureLoader(parser.options.manager); return { name: 'img_textures' }; });
    const names = Object.keys(ASSETS); let done = 0;
    const loadOne = async name => {
      for (const url of ASSETS[name]) {
        try { const g = await loader.loadAsync(url); done++; onProgress && onProgress(done / names.length); return g; }
        catch (e) { console.warn('Yuklab boʻlmadi:', url); }
      }
      done++; onProgress && onProgress(done / names.length); return null;
    };
    const res = await Promise.all(names.map(loadOne));
    const got = Object.fromEntries(names.map((n, i) => [n, res[i]]));
    if (!got.avatar) throw new Error('avatar');
    const clips = {};
    for (const n of names) if (n !== 'avatar' && got[n] && got[n].animations[0]) clips[n] = prepClip(got[n].animations[0].clone());
    for (let i = 0; i < 2; i++) {
      const b = new Boxer(got.avatar, clips, LOOKS[i], i);
      b.onWhoosh = () => this.sfx && this.sfx.whoosh();
      this.boxers.push(b); this.scene.add(b.root);
    }
    this.boxers[0].opp = this.boxers[1]; this.boxers[1].opp = this.boxers[0];
    this.toCorners(true);
    this.ready = true;
  }
  /* ---------- joylashuv ---------- */
  fightSpot(i) {
    const d = V(Math.cos(this.ang), 0, -Math.sin(this.ang)).multiplyScalar(GAP / 2);
    return i === 0 ? this.center.clone().sub(d) : this.center.clone().add(d);
  }
  fightYaw(i) { const a = Math.PI / 2 + this.ang; return i === 0 ? a : a - Math.PI; }
  toCorners(instant, onDone) {
    let left = 2;
    this.boxers.forEach((b, i) => {
      const c = CORNER[i].clone(), yaw = Math.atan2(-c.x, -c.z);
      if (instant) { b.place(c, yaw); b.stand(yaw); return; }
      b.walkTo(c, () => { b.stand(yaw); if (--left === 0 && onDone) onDone(); });
    });
  }
  toCenter(onDone) {
    this.center.set(0, 0, 0.2); this.ang = this.angT = 0;
    let left = 2;
    this.boxers.forEach((b, i) => b.walkTo(this.fightSpot(i), () => { b.yawT = this.fightYaw(i); b.guard(); if (--left === 0 && onDone) onDone(); }));
  }
  /* Jang paytida bokschilar ringda sekin aylanib yuradi */
  updateFight(dt) {
    const [a, b] = this.boxers;
    if (!a || a.mode !== 'guard' || b.mode !== 'guard') return;
    this.angT = 0.32 * Math.sin(this.time * 0.11) + 0.12 * Math.sin(this.time * 0.29);
    this.ang = lerp(this.ang, this.angT, 1 - Math.exp(-0.8 * dt));
    this.center.x = 0.35 * Math.sin(this.time * 0.07); this.center.z = 0.2 + 0.25 * Math.sin(this.time * 0.09 + 1);
    for (let i = 0; i < 2; i++) { const bx = this.boxers[i]; bx.base.lerp(this.fightSpot(i), 1 - Math.exp(-3 * dt)); bx.yawT = this.fightYaw(i); }
  }
  /* ---------- kamera ---------- */
  setShot(name) { this.shot = name; }
  updateCam(dt) {
    const [a, b] = this.boxers;
    const mid = a ? a.base.clone().add(b.base).multiplyScalar(0.5) : V();
    let pos, look, fov = 34;
    const fit = clamp(1.55 / (this.visAspect || 1.6), 0.8, 2.2);   // tor ekranda uzoqroqdan
    if (this.shot === 'fight') {
      // ikkala bokschi toʻliq koʻrinadigan masofa (panellar orasidagi koʻrinadigan qism uchun)
      const tn = Math.tan(THREE.MathUtils.degToRad(fov / 2)), va = this.visAspect || 1.6;
      const dist = clamp(Math.max(2.35 / (2 * tn), 2.9 / (2 * tn * va)), 3.4, 9);
      const side = this.ang * 0.55;
      pos = mid.clone().add(V(Math.sin(side) * dist, 1.75 + dist * 0.24, Math.cos(side) * dist));
      look = mid.clone().add(V(0, 0.98, 0));
    } else if (this.shot === 'ko') {
      const down = this.koBoxer ? this.koBoxer.root.position : mid;
      // kamera ring ichidan, yiqilgan bokschiga yuqoridan qaraydi (arqonlar kadrni toʻsmaydi)
      const dir = V(-down.x, 0, 1.2 - down.z); if (dir.lengthSq() < 0.01) dir.set(0, 0, 1); dir.normalize();
      pos = down.clone().addScaledVector(dir, 2.3).add(V(0, 2.3 + 0.8 * fit, 0));
      pos.x = clamp(pos.x, -2.6, 2.6); pos.z = clamp(pos.z, -2.6, 2.6);
      look = down.clone().add(V(0, 0.35, 0));
    } else if (this.shot === 'winner') {
      const w = this.winBoxer ? this.winBoxer.root.position : mid;
      pos = w.clone().add(V(0, 1.65, 3.0 * fit)); look = w.clone().add(V(0, 1.3, 0));
    } else {   // umumiy plan
      pos = V(0, 3.4, 9.6 * Math.max(1, fit * 0.8)); look = V(0, 0.9, -0.4);
    }
    const k = 1 - Math.exp(-(this.shot === 'fight' ? 2.2 : 1.4) * dt);
    this.cv.pos.lerp(pos, k); this.cv.look.lerp(look, k);
    this.shake = Math.max(0, this.shake - dt * 2.8);
    const sh = this.shake * this.shake * 0.06;
    this.cam.position.copy(this.cv.pos).add(V(rand(-sh, sh), rand(-sh, sh), 0));
    this.cam.lookAt(this.cv.look);
    // vertikal koʻrish burchagi: koʻrinadigan qism (panellar orasidagi) uchun
    const f = clamp(fov / (this.visFrac || 1), 20, 70);
    if (Math.abs(this.cam.fov - f) > 0.01) { this.cam.fov = f; this.cam.updateProjectionMatrix(); }
  }
  /* ---------- kadr ---------- */
  frame() {
    const raw = this.clock.getDelta(), dt = Math.min(raw, 0.05);
    this.time += dt; this.frameNo++;
    this.monitor(raw);
    if (this.ready) {
      this.updateFight(dt);
      for (const b of this.boxers) b.update(dt);
    }
    this.updateCrowd(dt);
    this.updateCam(dt);
    this.r.render(this.scene, this.cam);
  }
}

/* =====================================================================
   7. Oʻyin mantigʻi va interfeys
   ===================================================================== */
const $ = id => document.getElementById(id);
const sfx = new Sfx();
const LEVEL_NAMES = { C: 'Oson', B: 'Oʻrtacha', A: 'Qiyin' };
const TOPIC_KEYS = ['tub', 'ekub', 'bol', 'oxr'];
const TOPIC_SHORT = { tub: 'Tub sonlar, boʻlinish', ekub: 'EKUB va EKUK', bol: 'Sonning boʻluvchilari', oxr: 'Oxirgi raqam' };
const KO_HITS = 5;               // ketma-ket shuncha zarba — nokaut
const KO_MISS = 5;               // ketma-ket shuncha xato javob — ham nokaut
const BREAK_SEC = 10;            // raundlar orasidagi tanaffus
const MAX_DIGITS = 7;

const store = {
  get(k, d) { try { const v = localStorage.getItem(k); return v === null ? d : JSON.parse(v); } catch (e) { return d; } },
  set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch (e) { /* saqlab boʻlmasa ham oʻyin davom etadi */ } }
};
const cfg = Object.assign({ names: ['Qizil burchak', 'Koʻk burchak'], topics: ['all'], level: 'B', rounds: 3, minutes: 2 }, store.get('mb3d-settings', {}));

/* ---------- 3D sahna ---------- */
const arena = new Arena($('scene'), $('stage'));
let has3d = false;
try { has3d = arena.init(); } catch (e) { console.warn(e); }
arena.sfx = sfx;
if (has3d) {
  arena.loadBoxers(p => { $('loaderText').textContent = `3D ring yuklanmoqda… ${Math.round(p * 100)}%`; })
    .then(() => { $('loader').hidden = true; arena.setShot('wide'); })
    .catch(e => { console.warn(e); $('loaderText').textContent = 'Bokschilar modeli yuklanmadi — oʻyinni baribir oʻynash mumkin.'; setTimeout(() => { $('loader').hidden = true; }, 2500); });
} else {
  $('loaderText').textContent = 'Brauzeringiz 3D grafikani qoʻllamaydi — oʻyin 3D sahnasiz davom etadi.';
  setTimeout(() => { $('loader').hidden = true; }, 2500);
}
const B = i => (arena.ready ? arena.boxers[i] : null);

/* ---------- oʻyin holati ---------- */
let S = null;          // joriy jang
let tickId = 0;

function newMatch() {
  const topics = cfg.topics.includes('all') ? TOPIC_KEYS.slice() : cfg.topics.slice();
  S = {
    phase: 'intro', round: 1, rounds: cfg.rounds, roundMs: cfg.minutes * 60000, left: cfg.minutes * 60000,
    names: cfg.names.slice(), topics, level: cfg.level,
    total: [0, 0], roundPts: [[0, 0]], streak: [0, 0], recv: [0, 0],
    correct: [0, 0], wrong: [0, 0], times: [[], []], bestRun: [0, 0], run: [0, 0],
    used: new Set(), tq: [shuffleArr(topics.slice()), shuffleArr(topics.slice())],
    q: [null, null], input: ['', ''], lock: [true, true], winner: -1, how: '', paused: false, retry: [null, null], miss: [0, 0]
  };
}
function shuffleArr(a) { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; }

/* Har bir oʻyinchiga alohida savol; mavzular navbat bilan almashadi */
function nextTopic(i) {
  if (!S.tq[i].length) S.tq[i] = shuffleArr(S.topics.slice());
  return S.tq[i].shift();
}
/* Xato javob berilgan savol uslubi shu oʻyinchiga toʻgʻri topmaguncha qayta beriladi (sonlar har safar yangi) */
function newQuestion(i) {
  const like = S.retry[i];
  const topic = like ? like.topic : nextTopic(i);
  let q = QB.make(topic, S.level, S.used, like);
  if (!q) { S.used.clear(); q = QB.make(topic, S.level, S.used, like); }
  if (q && like) q.retry = (like.n || 0) + 1;
  S.q[i] = q; S.input[i] = ''; S.lock[i] = false; S.qStart = S.qStart || [0, 0]; S.qStart[i] = performance.now();
  renderPad(i, true);
}

/* ---------- panel (savol, javob, klaviatura) ---------- */
function renderPad(i, fresh) {
  const q = S && S.q[i];
  const pad = $('pad' + i);
  $('pn' + i).textContent = S ? S.names[i] : '';
  $('pt' + i).textContent = q ? `${TOPIC_SHORT[q.topic]} · ${LEVEL_NAMES[q.level]}` : '';
  $('pt' + i).classList.toggle('again', !!(q && q.retry));
  $('pr' + i).hidden = !(q && q.retry);
  if (fresh) {
    const el = $('q' + i);
    el.innerHTML = q ? q.text : '';
    fitText(el);
    $('fb' + i).textContent = ''; $('fb' + i).className = 'fb';
    pad.classList.remove('ok', 'bad');
  }
  const a = $('a' + i);
  a.textContent = S ? S.input[i] : '';
  a.classList.toggle('empty', !S || !S.input[i]);
  pad.classList.toggle('locked', !S || S.lock[i] || S.phase !== 'fight');
}
/* Savol matni panelga sigʻmasa, shriftni kichraytiramiz */
function fitText(el) {
  el.style.fontSize = '';
  let size = parseFloat(getComputedStyle(el).fontSize), n = 0;
  while (el.scrollHeight > el.clientHeight + 1 && size > 11 && n++ < 30) { size -= 1; el.style.fontSize = size + 'px'; }
}
function press(i, k) {
  if (!S || S.phase !== 'fight' || S.lock[i] || S.paused) return;
  sfx.init();
  if (k === 'del') S.input[i] = S.input[i].slice(0, -1);
  else if (k === 'ok') return submit(i);
  else if (S.input[i].length < MAX_DIGITS) S.input[i] = (S.input[i] === '0' ? '' : S.input[i]) + k;
  sfx.click();
  renderPad(i);
}
function submit(i) {
  if (!S.input[i]) { const a = $('a' + i); a.classList.remove('shake'); void a.offsetWidth; a.classList.add('shake'); return; }
  const q = S.q[i], val = Number(S.input[i]), ok = val === q.ans, j = 1 - i;
  S.lock[i] = true;
  S.times[i].push((performance.now() - S.qStart[i]) / 1000);
  const fb = $('fb' + i), pad = $('pad' + i);
  pad.classList.remove('ok', 'bad'); void pad.offsetWidth;
  if (ok) {
    S.retry[i] = null; S.miss[i] = 0;
    S.correct[i]++; S.total[i]++; S.roundPts[S.round - 1][i]++;
    S.recv[j]++; S.recv[i] = 0;
    S.run[i]++; S.bestRun[i] = Math.max(S.bestRun[i], S.run[i]);
    pad.classList.add('ok'); fb.className = 'fb ok'; fb.textContent = '✓ Toʻgʻri! Zarba tegdi';
    sfx.good();
    const fatal = S.recv[j] >= KO_HITS;
    throwPunch(i, true, fatal);
    if (fatal) { knockout(i); return renderAll(); }
    setTimeout(() => { if (S && S.phase === 'fight') newQuestion(i); }, 550);
  } else {
    S.wrong[i]++; S.run[i] = 0; S.miss[i]++;
    S.retry[i] = { topic: q.topic, gi: q.gi, style: q.style, n: q.retry || 0 };
    pad.classList.add('bad'); fb.className = 'fb bad';
    fb.innerHTML = `✗ Notoʻgʻri. Toʻgʻri javob: <b>${q.ans}</b> — zarba toʻsildi. Endi shunga oʻxshash savol beriladi.`;
    sfx.bad();
    throwPunch(i, false, false);
    if (S.miss[i] >= KO_MISS) {
      // 5 ta ketma-ket xato: zarbasi toʻsiladi, raqib javob zarbasi bilan nokautga yiqitadi
      fb.innerHTML = `✗ Notoʻgʻri. Toʻgʻri javob: <b>${q.ans}</b>. Ketma-ket ${KO_MISS} ta xato — nokaut!`;
      knockout(j, 'miss');
      setTimeout(() => { if (S && S.phase === 'ko') throwPunch(j, true, true); }, 550);
      return renderAll();
    }
    setTimeout(() => { if (S && S.phase === 'fight') newQuestion(i); }, 1900);
  }
  renderAll();
}
/* 3D: zarba. Toʻgʻri javob — tegadi, xato — raqib qoʻlqoplari bilan toʻsadi */
function throwPunch(i, landed, fatal) {
  const a = B(i), d = B(1 - i);
  const wpick = w => { let r = Math.random() * w.reduce((s, x) => s + x[1], 0); for (const [k, p] of w) if ((r -= p) <= 0) return k; return w[0][0]; };
  const type = fatal ? pick(['cross', 'hook', 'upper']) : landed ? wpick([['jab', 3], ['cross', 3], ['hook', 2], ['upper', 2]]) : wpick([['jab', 4], ['cross', 4], ['hook', 2]]);
  let done = false;
  const onHit = () => {
    if (done) return; done = true;
    if (landed) {
      sfx.punch(fatal ? 1.25 : 1); if (d) d.hit(type, fatal);
      arena.shake = fatal ? 1.4 : type === 'jab' ? 0.55 : 0.85; arena.excite = Math.min(1, arena.excite + (fatal ? 1 : 0.35));
      if (type !== 'jab' || fatal) sfx.ooh();
      hitFlash(1 - i);
    } else { sfx.block(); if (d) d.blocked(); arena.shake = 0.25; }
  };
  if (fatal && a) {
    // nokaut zarbasi navbat kutmaydi: boshqa zarbalar bekor qilinadi, raqib darhol yiqiladi
    a.queue.length = 0; a.act = null; if (a.react && a.react.kind !== 'ko') a.react = null;
    if (a.mode !== 'guard') { a.mode = 'guard'; a.ikWT = 1; a.play('idle'); }
    if (d) { d.queue.length = 0; d.act = null; }
    a.startPunch({ type, landed: true, onHit });
    setTimeout(onHit, 900);   // har qanday holatda ham (sekin qurilmada) yiqiladi
    return;
  }
  if (a) a.punch(type, landed, onHit); else setTimeout(onHit, 200);
}
function hitFlash(i) { const el = $('pad' + i); el.classList.remove('hurt'); void el.offsetWidth; el.classList.add('hurt'); }

/* ---------- hisob tablosi ---------- */
function renderAll() {
  if (!S) return;
  for (let i = 0; i < 2; i++) {
    $('n' + i).textContent = S.names[i];
    $('s' + i).textContent = S.total[i];
    $('r' + i).textContent = S.roundPts[S.round - 1] ? S.roundPts[S.round - 1][i] : 0;
    const pips = $('pips' + i).children, n = S.recv[i];
    for (let k = 0; k < KO_HITS; k++) pips[k].className = 'pip' + (k < n ? (n >= KO_HITS - 1 ? ' on danger' : ' on') : '');
    $('sbp' + i).classList.toggle('danger', (n >= KO_HITS - 1 || S.miss[i] >= KO_MISS - 1) && S.phase === 'fight');
    const ms = $('ms' + i), m = S.miss[i];
    ms.hidden = !m;
    ms.querySelector('b').textContent = `${m}/${KO_MISS}`;
    ms.classList.toggle('danger', m >= KO_MISS - 1);
    renderPad(i);
  }
  $('rnd').textContent = `${S.round}-RAUND / ${S.rounds}`;
  renderClock();
}
function renderClock() {
  const ms = Math.max(0, S.left), s = Math.ceil(ms / 1000);
  $('clock').textContent = `${String(Math.floor(s / 60)).padStart(2, '0')}:${String(s % 60).padStart(2, '0')}`;
  $('clock').classList.toggle('low', s <= 10 && S.phase === 'fight');
}
/* Raund vaqti (pauzada toʻxtaydi) */
let lastT = 0;
function tick(now) {
  tickId = requestAnimationFrame(tick);
  const dt = lastT ? now - lastT : 0; lastT = now;
  if (!S || S.phase !== 'fight' || S.paused) return;
  const before = Math.ceil(S.left / 1000);
  S.left -= dt;
  const s = Math.ceil(S.left / 1000);
  if (s !== before) { renderClock(); if (s <= 10 && s > 0) sfx.click(); }
  if (S.left <= 0) endRound();
}

/* ---------- katta yozuvlar (sahnada) ---------- */
let callT = 0;
function call(text, cls = '', ms = 1600) {
  const el = $('call');
  el.innerHTML = text; el.className = 'call show ' + cls; el.hidden = false;
  clearTimeout(callT); if (ms) callT = setTimeout(() => { el.className = 'call'; }, ms);
}

/* ---------- jang bosqichlari ---------- */
const wait = ms => new Promise(r => setTimeout(r, ms));
let flow = 0;   // eski jarayonlarni bekor qilish uchun
async function startMatch() {
  sfx.init();
  newMatch();
  const my = ++flow;
  showScreen('fight');
  for (const i of [0, 1]) { renderPad(i, true); }
  renderAll();
  if (arena.ready) {
    arena.boxers.forEach(b => b.reset());
    arena.toCorners(true); arena.setShot('wide');
  }
  await wait(500); if (my !== flow) return;
  await roundIntro(my);
}
async function roundIntro(my) {
  S.phase = 'intro'; S.left = S.roundMs; S.recv = [0, 0]; S.miss = [0, 0]; S.q = [null, null]; S.input = ['', ''];
  for (const i of [0, 1]) renderPad(i, true);
  if (!S.roundPts[S.round - 1]) S.roundPts[S.round - 1] = [0, 0];
  renderAll();
  call(`<small>${S.round === S.rounds && S.rounds > 1 ? 'SOʻNGGI' : ''}</small>${S.round}-RAUND`, 'round', 2200);
  if (arena.ready) {
    await new Promise(res => arena.toCenter(res)); if (my !== flow) return;
    arena.setShot('fight');
  } else await wait(1500);
  if (my !== flow) return;
  await wait(300); if (my !== flow) return;
  sfx.bell(1); sfx.swell(0.1, 1);
  call('JANG!', 'go', 900);
  S.phase = 'fight';
  newQuestion(0); newQuestion(1);
  renderAll();
}
async function endRound() {
  const my = flow;
  S.phase = 'break'; S.left = 0; S.lock = [true, true];
  renderAll();
  sfx.bell(3); sfx.swell(0.12, 1.5);
  call('RAUND TUGADI', 'end', 1800);
  await wait(1500); if (my !== flow) return;
  if (arena.ready) { arena.boxers.forEach(b => { b.queue.length = 0; }); arena.toCorners(false); arena.setShot('wide'); }
  if (S.round >= S.rounds) { await wait(1200); if (my !== flow) return; return finishByPoints(); }
  showBreak(my);
}
function showBreak(my) {
  const r = S.round - 1, rp = S.roundPts[r];
  $('brTitle').textContent = `${S.round}-raund yakunlandi`;
  $('brBody').innerHTML = `
    <div class="duel"><div class="side red"><b>${esc(S.names[0])}</b><span>${rp[0]}</span></div><div class="vs">raund</div><div class="side blue"><span>${rp[1]}</span><b>${esc(S.names[1])}</b></div></div>
    <div class="duel sub"><div class="side red"><span>${S.total[0]}</span></div><div class="vs">jami ochko</div><div class="side blue"><span>${S.total[1]}</span></div></div>
    <p class="note">${rp[0] === rp[1] ? 'Raund teng tugadi.' : `Raundda <b>${esc(S.names[rp[0] > rp[1] ? 0 : 1])}</b> koʻproq zarba berdi.`}</p>`;
  $('breakM').hidden = false;
  let left = BREAK_SEC;
  const upd = () => { $('brNext').textContent = `${S.round + 1}-raundni boshlash (${left})`; };
  upd();
  clearInterval(S.brI);
  S.brI = setInterval(() => { if (S.paused) return; left--; upd(); if (left <= 0) nextRound(my); }, 1000);
}
function nextRound(my) {
  if (!S || my !== flow || S.phase !== 'break') return;
  clearInterval(S.brI); $('breakM').hidden = true;
  S.round++;
  roundIntro(my);
}
/* Nokaut: zarba tegadi → yiqiladi → hakam sanaydi → gʻolib quvonadi */
async function knockout(w, why) {
  const my = flow, l = 1 - w;
  S.phase = 'ko'; S.lock = [true, true]; S.winner = w;
  S.how = `Nokaut · ${S.round}-raund, ${fmtTime(S.roundMs - S.left)}` + (why === 'miss' ? ` · ${esc(S.names[l])} ketma-ket ${KO_MISS} ta xato javob berdi` : '');
  renderAll();
  // bokschi yiqila boshlaguncha kutamiz, keyin "NOKAUT!" va kamera
  if (arena.ready) { for (let k = 0; k < 60 && B(l).mode !== 'ko'; k++) { await wait(50); if (my !== flow) return; } await wait(450); }
  else await wait(300);
  if (my !== flow) return;
  call('NOKAUT!', 'ko', 1400);
  if (arena.ready) { arena.koBoxer = B(l); arena.setShot('ko'); }
  sfx.cheer(); arena.excite = 1;
  await wait(1300); if (my !== flow) return;
  const cnt = $('count'); cnt.hidden = false;
  for (let k = 1; k <= 10; k++) {
    cnt.textContent = k; cnt.classList.remove('pop'); void cnt.offsetWidth; cnt.classList.add('pop'); sfx.count();
    await wait(560); if (my !== flow) { cnt.hidden = true; return; }
  }
  cnt.hidden = true;
  sfx.bell(3); sfx.cheer();
  if (arena.ready) { const wb = B(w); wb.yawT = 0; wb.win(pick(['hooray', 'flex', 'fans'])); arena.winBoxer = wb; arena.setShot('winner'); }
  call(`<small>GʻOLIB</small>${esc(S.names[w])}`, 'win', 2600);
  await wait(3200); if (my !== flow) return;
  showResult();
}
async function finishByPoints() {
  const my = flow;
  S.phase = 'end';
  const [a, b] = S.total;
  S.winner = a === b ? -1 : a > b ? 0 : 1;
  S.how = S.winner < 0 ? `Durang · ${a} : ${b}` : `Ochkolar boʻyicha · ${a} : ${b}`;
  if (arena.ready && S.winner >= 0) {
    const wb = B(S.winner), lb = B(1 - S.winner);
    await new Promise(res => { let n = 0; const chk = () => { if (wb.mode === 'stand' || ++n > 40) res(); else setTimeout(chk, 100); }; chk(); });
    if (my !== flow) return;
    wb.walkTo(V(wb.idx === 0 ? -0.6 : 0.6, 0, 0.6), () => { wb.yawT = 0; wb.win(pick(['hooray', 'flex', 'fans'])); });
    arena.winBoxer = wb; arena.setShot('winner'); lb.lose();
  }
  sfx.cheer(); arena.excite = 1;
  call(S.winner < 0 ? 'DURANG' : `<small>GʻOLIB</small>${esc(S.names[S.winner])}`, 'win', 2600);
  await wait(3400); if (my !== flow) return;
  showResult();
}
function showResult() {
  S.phase = 'end';
  const w = S.winner;
  $('resTitle').innerHTML = w < 0 ? 'Durang!' : `<span class="${w ? 'blue' : 'red'}-t">${esc(S.names[w])}</span> gʻolib!`;
  $('resHow').textContent = S.how;
  const avg = i => S.times[i].length ? (S.times[i].reduce((x, y) => x + y, 0) / S.times[i].length).toFixed(1) + ' s' : '—';
  const acc = i => { const n = S.correct[i] + S.wrong[i]; return n ? Math.round(S.correct[i] / n * 100) + '%' : '—'; };
  const rows = S.roundPts.map((rp, k) => `<tr><td>${k + 1}-raund</td><td class="red-t">${rp[0]}</td><td class="blue-t">${rp[1]}</td></tr>`).join('');
  $('resBody').innerHTML = `
    <table class="tbl"><thead><tr><th></th><th class="red-t">${esc(S.names[0])}</th><th class="blue-t">${esc(S.names[1])}</th></tr></thead>
    <tbody>${rows}
      <tr class="sum"><td>Jami ochko</td><td>${S.total[0]}</td><td>${S.total[1]}</td></tr>
      <tr><td>Toʻgʻri javoblar</td><td>${S.correct[0]}</td><td>${S.correct[1]}</td></tr>
      <tr><td>Xato javoblar</td><td>${S.wrong[0]}</td><td>${S.wrong[1]}</td></tr>
      <tr><td>Aniqlik</td><td>${acc(0)}</td><td>${acc(1)}</td></tr>
      <tr><td>Oʻrtacha javob vaqti</td><td>${avg(0)}</td><td>${avg(1)}</td></tr>
      <tr><td>Eng uzun seriya</td><td>${S.bestRun[0]}</td><td>${S.bestRun[1]}</td></tr>
    </tbody></table>`;
  $('result').hidden = false;
}
const fmtTime = ms => { const s = Math.floor(ms / 1000); return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, '0')}`; };
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

/* ---------- pauza, chiqish, qayta boshlash ---------- */
function setPause(v) {
  if (!S || S.phase === 'end') return;
  S.paused = v; $('pauseM').hidden = !v; $('app').classList.toggle('paused', v);
  $('pauseBtn').textContent = v ? '▶ Davom' : '❚❚ Pauza';
}
function stopMatch() {
  flow++;
  if (S) clearInterval(S.brI);
  S = null;
  for (const id of ['breakM', 'result', 'pauseM', 'count']) $(id).hidden = true;
  $('call').className = 'call'; $('app').classList.remove('paused'); $('pauseBtn').textContent = '❚❚ Pauza';
  if (arena.ready) { arena.boxers.forEach(b => b.reset()); arena.toCorners(true); arena.setShot('wide'); }
}
function toSetup() { stopMatch(); showScreen('setup'); }
function ask(text, okText, onOk) {
  $('askText').textContent = text; $('askOk').textContent = okText; $('ask').hidden = false;
  const wasPaused = S && S.paused; if (S && !wasPaused) setPause(true);
  $('pauseM').hidden = true;
  const close = () => { $('ask').hidden = true; $('askOk').onclick = $('askNo').onclick = null; if (S && S.paused) $('pauseM').hidden = false; };
  $('askOk').onclick = () => { close(); onOk(); };
  $('askNo').onclick = () => { close(); if (S && !wasPaused) setPause(false); };
}

/* ---------- ekranlar va joylashuv ---------- */
function showScreen(name) {
  $('app').dataset.screen = name;
  $('setup').hidden = name !== 'setup';
  layout();
}
/* Panellar yopib turgan joyni hisobga olib, kamerani koʻrinadigan qismga moslaymiz */
function layout() {
  if (!has3d) return;
  const W = innerWidth, H = innerHeight;
  if ($('app').dataset.screen !== 'fight') { arena.setView({ left: 0, right: 0, top: 0, bottom: 0 }); return; }
  const r0 = $('pad0').getBoundingClientRect(), r1 = $('pad1').getBoundingClientRect(), sb = $('sb').getBoundingClientRect();
  const stacked = r0.top > H * 0.3;   // tor ekran: panellar pastda
  const tl = $('tools').getBoundingClientRect();
  if (stacked) arena.setView({ left: 0, right: 0, top: Math.max(sb.bottom, tl.bottom) / H, bottom: (H - Math.min(r0.top, r1.top)) / H });
  else arena.setView({ left: r0.right / W, right: (W - r1.left) / W, top: sb.bottom / H * 0.6, bottom: 0 });
}
addEventListener('resize', () => { layout(); if (S) for (const i of [0, 1]) fitText($('q' + i)); });

/* ---------- sozlamalar ---------- */
function renderSetup() {
  $('name0').value = cfg.names[0]; $('name1').value = cfg.names[1];
  document.querySelectorAll('#topics .chip').forEach(c => c.setAttribute('aria-pressed', cfg.topics.includes(c.dataset.t)));
  document.querySelectorAll('#levels .seg').forEach(c => c.setAttribute('aria-pressed', c.dataset.l === cfg.level));
  document.querySelectorAll('#mins .seg').forEach(c => c.setAttribute('aria-pressed', Number(c.dataset.m) === cfg.minutes));
  $('roundsV').textContent = cfg.rounds;
  $('roundsDn').disabled = cfg.rounds <= 1; $('roundsUp').disabled = cfg.rounds >= 11;
}
$('topics').addEventListener('click', e => {
  const c = e.target.closest('.chip'); if (!c) return;
  const t = c.dataset.t;
  if (t === 'all') cfg.topics = ['all'];
  else {
    let ts = cfg.topics.filter(x => x !== 'all');
    ts = ts.includes(t) ? ts.filter(x => x !== t) : [...ts, t];
    cfg.topics = ts.length && ts.length < TOPIC_KEYS.length ? ts : ['all'];
  }
  renderSetup();
});
$('levels').addEventListener('click', e => { const c = e.target.closest('.seg'); if (c) { cfg.level = c.dataset.l; renderSetup(); } });
$('mins').addEventListener('click', e => { const c = e.target.closest('.seg'); if (c) { cfg.minutes = Number(c.dataset.m); renderSetup(); } });
$('roundsDn').onclick = () => { cfg.rounds = Math.max(1, cfg.rounds - 1); renderSetup(); };
$('roundsUp').onclick = () => { cfg.rounds = Math.min(11, cfg.rounds + 1); renderSetup(); };
for (const i of [0, 1]) $('name' + i).addEventListener('input', e => { e.target.value = e.target.value.slice(0, 15); });
$('startBtn').onclick = () => {
  cfg.names = [0, 1].map(i => $('name' + i).value.trim().slice(0, 15) || (i ? 'Koʻk burchak' : 'Qizil burchak'));
  store.set('mb3d-settings', cfg);
  startMatch();
};

/* ---------- klaviaturalar (sensorli ekran: ikki oʻyinchi bir vaqtda bosishi mumkin) ---------- */
for (const i of [0, 1]) {
  const keys = $('keys' + i);
  keys.innerHTML = ['1', '2', '3', '4', '5', '6', '7', '8', '9', 'del', '0', 'ok'].map(k =>
    `<button type="button" class="key${k === 'ok' ? ' ok' : k === 'del' ? ' del' : ''}" data-k="${k}" aria-label="${k === 'del' ? 'Oʻchirish' : k === 'ok' ? 'Zarba berish' : k}">${k === 'del' ? '⌫' : k === 'ok' ? 'ZARBA!' : k}</button>`).join('');
  keys.addEventListener('pointerdown', e => {
    const b = e.target.closest('.key'); if (!b) return;
    e.preventDefault();
    b.classList.add('down'); setTimeout(() => b.classList.remove('down'), 120);
    press(i, b.dataset.k);
  });
  keys.addEventListener('contextmenu', e => e.preventDefault());
}
/* Kompyuter klaviaturasi: chap oʻyinchi — yuqoridagi raqamlar, Backspace, Space;
   oʻng oʻyinchi — oʻngdagi raqamli blok (Numpad), Numpad "." yoki "−", Enter */
addEventListener('keydown', e => {
  if (!S || e.target.tagName === 'INPUT') return;
  if (e.code === 'Escape') { setPause(!S.paused); return; }
  let i = -1, k = null;
  if (/^Digit\d$/.test(e.code)) { i = 0; k = e.code.slice(5); }
  else if (e.code === 'Backspace') { i = 0; k = 'del'; }
  else if (e.code === 'Space') { i = 0; k = 'ok'; }
  else if (/^Numpad\d$/.test(e.code)) { i = 1; k = e.code.slice(6); }
  else if (e.code === 'NumpadDecimal' || e.code === 'NumpadSubtract') { i = 1; k = 'del'; }
  else if (e.code === 'NumpadEnter' || e.code === 'Enter') { i = 1; k = 'ok'; }
  if (i < 0) return;
  e.preventDefault(); press(i, k);
});

/* ---------- tugmalar ---------- */
$('pauseBtn').onclick = () => setPause(!(S && S.paused));
$('resumeBtn').onclick = () => setPause(false);
$('exitBtn').onclick = () => ask('Jangni toʻxtatib, sozlamalarga qaytasizmi? Natijalar saqlanmaydi.', 'Ha, chiqish', toSetup);
$('restartBtn').onclick = () => ask('Jang boshidan boshlansinmi? Hozirgi natijalar oʻchadi.', 'Qayta boshlash', () => { stopMatch(); startMatch(); });
$('brNext').onclick = () => nextRound(flow);
$('againBtn').onclick = () => { stopMatch(); startMatch(); };
$('setupBtn').onclick = toSetup;
let soundOn = store.get('mb3d-sound', true);
const renderSound = () => { $('soundBtn').textContent = soundOn ? '🔊' : '🔇'; $('soundBtn').setAttribute('aria-pressed', soundOn); sfx.setOn(soundOn); };
$('soundBtn').onclick = () => { soundOn = !soundOn; store.set('mb3d-sound', soundOn); sfx.init(); renderSound(); };
renderSound();
/* Grafika sifati */
const QMODES = ['auto', 'high', 'mid', 'low'], QLABEL = { auto: 'Avto', high: 'Yuqori', mid: 'Oʻrta', low: 'Past' };
const renderQ = () => { $('qualityBtn').textContent = 'Sifat: ' + QLABEL[arena.mode || 'auto']; };
$('qualityBtn').onclick = () => {
  const m = QMODES[(QMODES.indexOf(arena.mode || 'auto') + 1) % QMODES.length];
  arena.setQuality(m); arena.startLevel = arena.level; store.set('mb3d-quality', m); try { localStorage.setItem('mb3d-quality', m); } catch (e) { /* */ }
  renderQ();
};
renderQ();
/* Toʻliq ekran (brauzer ruxsat bermasa — sahifa ichida kengaytiramiz) */
const fsEl = () => document.fullscreenElement || document.webkitFullscreenElement;
function toggleFs() {
  const app = $('app');
  if (fsEl()) { (document.exitFullscreen || document.webkitExitFullscreen).call(document); return; }
  if (app.classList.contains('pseudo-fs')) { app.classList.remove('pseudo-fs'); renderFs(); return; }
  const req = app.requestFullscreen || app.webkitRequestFullscreen;
  if (req) Promise.resolve(req.call(app)).catch(() => { app.classList.add('pseudo-fs'); renderFs(); });
  else { app.classList.add('pseudo-fs'); renderFs(); }
}
function renderFs() { const on = !!fsEl() || $('app').classList.contains('pseudo-fs'); $('fsBtn').textContent = on ? '⤡' : '⤢'; $('fsBtn').title = on ? 'Toʻliq ekrandan chiqish' : 'Toʻliq ekran'; setTimeout(layout, 50); }
$('fsBtn').onclick = toggleFs;
document.addEventListener('fullscreenchange', renderFs); document.addEventListener('webkitfullscreenchange', renderFs);
/* Sahifa kattalashib ketmasin (ikki marta bosish, chimdish, Ctrl + gʻildirak) */
let lastTouch = 0;
document.addEventListener('touchend', e => { const n = Date.now(); if (n - lastTouch < 350) e.preventDefault(); lastTouch = n; }, { passive: false });
document.addEventListener('touchmove', e => { if (e.touches.length > 1 || e.scale && e.scale !== 1) e.preventDefault(); }, { passive: false });
for (const ev of ['gesturestart', 'gesturechange', 'gestureend']) document.addEventListener(ev, e => e.preventDefault(), { passive: false });
document.addEventListener('dblclick', e => e.preventDefault(), { passive: false });
addEventListener('wheel', e => { if (e.ctrlKey) e.preventDefault(); }, { passive: false });
addEventListener('keydown', e => { if ((e.ctrlKey || e.metaKey) && ['+', '-', '=', '0'].includes(e.key)) e.preventDefault(); });
document.addEventListener('visibilitychange', () => { if (document.hidden && S && S.phase === 'fight' && !S.paused) setPause(true); });

renderSetup();
showScreen('setup');
tickId = requestAnimationFrame(tick);
window.__mb = { get S() { return S; }, arena, QB, press, submit, startMatch, cfg, endRound, setPause };
