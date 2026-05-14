// ─── Pair arithmetic: numbers of the form u + v√w ────────────────────────────

function pairMul(a, b, w) {
  return {
    u: a.u * b.u + a.v * b.v * w,
    v: a.u * b.v + a.v * b.u,
  };
}

function pairAdd(a, b) { return { u: a.u + b.u, v: a.v + b.v }; }

function pairPow(A, n, w) {
  if (n === 0) return { u: 1n, v: 0n };
  let result = { u: 1n, v: 0n };
  let base = { u: A.u, v: A.v };
  let e = BigInt(n);
  while (e > 0n) {
    if (e & 1n) result = pairMul(result, base, w);
    base = pairMul(base, base, w);
    e >>= 1n;
  }
  return result;
}

// Scale pair by plain BigInt (multiply by integer)
function pairScaleInt(p, k) { return { u: p.u * k, v: p.v * k }; }

// Divide pair by plain BigInt (exact)
function pairDivInt(p, k) {
  if (p.u % k !== 0n || p.v % k !== 0n) {
    throw new Error(`Division not exact: (${p.u} + ${p.v}√w) ÷ ${k}`);
  }
  return { u: p.u / k, v: p.v / k };
}

// ─── BigInt utilities ─────────────────────────────────────────────────────────

function bigAbs(n) { return n < 0n ? -n : n; }

function bigGcd(a, b) {
  a = bigAbs(a); b = bigAbs(b);
  while (b > 0n) { [a, b] = [b, a % b]; }
  return a;
}

function bigPow2(exp) {
  // 2^exp as BigInt
  return 1n << BigInt(exp);
}

function digitCount(n) {
  const s = n.toString();
  return s.startsWith('-') ? s.length - 1 : s.length;
}

function fmtFull(n) { return n.toString(); }

function fmtShort(n, maxLen = 16) {
  const s = n.toString();
  if (s.length <= maxLen) return s;
  const neg = s.startsWith('-');
  const digits = neg ? s.slice(1) : s;
  const half = Math.floor((maxLen - 2) / 2);
  return `${neg ? '-' : ''}${digits.slice(0, half)}…${digits.slice(-half)}`;
}

function fmtSummaryN(n, maxLen = 12) {
  const s = n.toString();
  if (s.length <= maxLen) return { text: s, isLong: false };
  return { text: fmtShort(n, maxLen), isLong: true };
}

// Cumulative sum starting at 0
function cumSum(arr) {
  const out = [0];
  for (let i = 0; i < arr.length; i++) out.push(out[i] + arr[i]);
  return out;
}

// ─── √z display label ─────────────────────────────────────────────────────────

function sqrtLabel(W) {
  return W < 0 ? `√${-W}i` : `√${W}`;
}

// ─── Pair GCD helpers ─────────────────────────────────────────────────────────

// Divide pair a by pair d using conjugate: (a)(d̄) / norm(d)
// Returns null if not exact.
function pairDivByPairOrNull(a, d, w) {
  // norm(d) = d.u² - d.v²·w
  const N = d.u * d.u - d.v * d.v * w;
  if (N === 0n) return null; // degenerate divisor
  // (a.u + a.v√w)(d.u - d.v√w) = (a.u·d.u - a.v·d.v·w) + (a.v·d.u - a.u·d.v)√w
  const ru = a.u * d.u - a.v * d.v * w;
  const rv = a.v * d.u - a.u * d.v;
  if (ru % N !== 0n || rv % N !== 0n) return null;
  return { u: ru / N, v: rv / N };
}

function pairDivByPair(a, d, w) {
  const r = pairDivByPairOrNull(a, d, w);
  if (!r) throw new Error(`Pair division not exact`);
  return r;
}

function pairDividesPair(d, a, w) {
  return pairDivByPairOrNull(a, d, w) !== null;
}

function pairDividesAll(d, pairs, w) {
  return pairs.every(p => pairDividesPair(d, p, w));
}

// Return all divisors of n (as BigInt) up to bound, sorted ascending.
function getSmallDivisors(n, bound) {
  const divs = [];
  const absN = bigAbs(n);
  const lim  = absN < bound ? absN : bound;
  for (let i = 1n; i * i <= lim; i++) {
    if (absN % i === 0n) {
      divs.push(i);
      if (i !== absN / i) divs.push(absN / i);
    }
  }
  divs.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  return divs;
}

// Find all pairs (x, y) with x² - y²·w = N, for small |y|.
// We search y from 0 upward and check if (N + y²w) is a perfect square.
function pairsWithNorm(N, w) {
  // Find pairs (x,y) with x² - y²·w = N  →  x² = N + y²·w
  const results = [];
  const MAX_Y = 1000n;
  for (let y = 0n; y <= MAX_Y; y++) {
    const target = N + y * y * w;
    if (target < 0n) { if (y === 0n && w >= 0n) break; continue; }
    const x = bigSqrt(target);
    if (x * x === target) {
      if (y === 0n) {
        if (x > 0n) { results.push({ u: x, v: 0n }); results.push({ u: -x, v: 0n }); }
      } else {
        results.push({ u: x, v: y }); results.push({ u: x, v: -y });
        if (x > 0n) { results.push({ u: -x, v: y }); results.push({ u: -x, v: -y }); }
      }
    }
  }
  return results;
}

// Integer square root (floor)
function bigSqrt(n) {
  if (n < 0n) return -1n;
  if (n === 0n) return 0n;
  let x = BigInt(Math.floor(Math.sqrt(Number(n))));
  // Newton's method correction for large n
  while (true) {
    const x1 = (x + n / x) >> 1n;
    if (x1 >= x) break;
    x = x1;
  }
  return x;
}

// ─── Core computation ─────────────────────────────────────────────────────────
//
// A = {u, v} pair, w = W (BigInt), sequence = [n1, n2, ...] even-step counts
//
// cum = cumulative sum starting at 0: [0, n1, n1+n2, ...]
// lastCum = cum[length] = total even steps
// L = sequence.length = number of odd operations
//
// A^L = pairPow(A, L, w)
// b = { u: 2^lastCum - A^L.u, v: -A^L.v }
//
// start = sum_{i=0}^{L-1} 2^cum[i] * A^(L-1-i)
// All terms are pairs scaled by plain integers (powers of 2), no fractions needed.
//
// Cycle: start → ×A+b → ÷2 (×evens[0]) → ×A+b → ÷2 (×evens[1]) → ...

function computeCollatzIrrational(U, V, W, sequence, reduce) {
  const L = sequence.length;
  const bigW = BigInt(W);
  const A = { u: BigInt(U), v: BigInt(V) };

  const cum = cumSum(sequence);
  const lastCum = cum[cum.length - 1];

  const AL = pairPow(A, L, bigW);
  const pow2last = bigPow2(lastCum);

  // b = { u: 2^lastCum - A^L.u,  v: -A^L.v }
  const b = { u: pow2last - AL.u, v: -AL.v };

  // start = sum_{i=0}^{L-1}  2^cum[i]  *  A^(L-1-i)
  // Each term is a pair scaled by an integer — no fractions.
  let start = { u: 0n, v: 0n };
  const cumNoLast = cum.slice(0, L);
  for (let i = 0; i < L; i++) {
    const pow2 = bigPow2(cumNoLast[i]);
    const Apow = pairPow(A, L - 1 - i, bigW);
    start.u += pow2 * Apow.u;
    start.v += pow2 * Apow.v;
  }

  const bDisplayU = fmtShort(b.u, 8);
  const bDisplayV = fmtShort(b.v, 8);
  const bDisplay  = `${bDisplayU} + ${bDisplayV}${sqrtLabel(W)}`;

  let cycleSteps = buildCycle(A, bigW, b, start, sequence, bDisplay, W);

  if (reduce) {
    const divOutputs = cycleSteps.filter(s => s.type === 'div').map(s => s.pair);
    const oddInputs  = [start, ...divOutputs.slice(0, -1)];

    // Find the best pair divisor (x + y√z) that divides all odd inputs and b.
    // Strategy:
    // 1. Compute norm of each value: norm(a+b√z) = a²-b²z (a plain integer).
    // 2. GCD of all those norms = normGcd. Any common pair divisor must have
    //    norm that divides normGcd, so its norm N is a divisor of normGcd.
    // 3. For each divisor N of normGcd (in order of increasing |N|), find all
    //    integer pairs (x,y) with x²-y²z = N (bounded search), and check if
    //    that pair divides all values cleanly. Take the first valid one.
    // 4. Fall back to integer scalar GCD if no pair divisor found.

    const pairNorm = p => p.u * p.u - p.v * p.v * bigW;

    let pairDivisor = null;

    // Step 1: try start itself — if it divides everything, it's the GCD.
    if (
      start.u !== 0n || start.v !== 0n
    ) {
      if (pairDividesAll(start, oddInputs, bigW) && pairDividesPair(start, b, bigW)) {
        pairDivisor = start;
      }
    }

    // Step 2: if start didn't work, search via norm-GCD approach.
    // Include norm=1 (units) since those can still be valid pair divisors.
    if (!pairDivisor) {
      const normsToCheck = [...oddInputs, b].map(p => bigAbs(pairNorm(p))).filter(n => n > 0n);
      let normGcd = normsToCheck.length > 0 ? normsToCheck[0] : 0n;
      for (const n of normsToCheck) normGcd = bigGcd(normGcd, n);

      // Build divisor list: always include 1 (for units), then divisors of normGcd
      const divisors = normGcd > 0n ? getSmallDivisors(normGcd, 10000n) : [1n];
      if (!divisors.includes(1n)) divisors.unshift(1n);

      outer:
      for (const N of divisors) {
        // Search both +N and -N as possible norms (norm can be negative)
        for (const signedN of [N, -N]) {
          const candidates = pairsWithNorm(signedN, bigW);
          for (const cand of candidates) {
            if (cand.v === 0n) continue; // handled by integer GCD fallback
            if (pairDividesAll(cand, oddInputs, bigW) && pairDividesPair(cand, b, bigW)) {
              pairDivisor = cand;
              break outer;
            }
          }
        }
      }
    }

    if (pairDivisor) {
      // Divide start and b by the pair divisor
      start = pairDivByPair(start, pairDivisor, bigW);
      const newB = pairDivByPair(b, pairDivisor, bigW);
      const newBDisplayU = fmtShort(newB.u, 8);
      const newBDisplayV = fmtShort(newB.v, 8);
      const newBDisplay  = `${newBDisplayU} + ${newBDisplayV}${sqrtLabel(W)}`;
      cycleSteps = buildCycle(A, bigW, newB, start, sequence, newBDisplay, W);
      return { start, b: newB, A, W, L, lastCum, gcdUsed: pairDivisor, sequence, cycleSteps };
    }

    // Fall back: integer scalar GCD
    let g = 0n;
    for (const p of oddInputs) {
      const pg = bigGcd(bigAbs(p.u), bigAbs(p.v));
      g = g === 0n ? pg : bigGcd(g, pg);
      if (g === 1n) break;
    }
    if (g > 1n) g = bigGcd(g, bigGcd(bigAbs(b.u), bigAbs(b.v)));

    if (g > 1n) {
      start = { u: start.u / g, v: start.v / g };
      const newB = { u: b.u / g, v: b.v / g };
      const newBDisplayU = fmtShort(newB.u, 8);
      const newBDisplayV = fmtShort(newB.v, 8);
      const newBDisplay  = `${newBDisplayU} + ${newBDisplayV}${sqrtLabel(W)}`;
      cycleSteps = buildCycle(A, bigW, newB, start, sequence, newBDisplay, W);
      return { start, b: newB, A, W, L, lastCum, gcdUsed: g, sequence, cycleSteps };
    }
  }

  return { start, b, A, W, L, lastCum, gcdUsed: null, sequence, cycleSteps };
}

function buildCycle(A, bigW, b, start, sequence, bDisplay, W) {
  const cycle = [];
  let cur = { ...start };

  // A display for op label
  const aVSign = A.v < 0n ? ' − ' : ' + ';
  const aVAbs  = bigAbs(A.v);
  const aDisplay = `${A.u}${aVSign}${aVAbs}${sqrtLabel(W)}`;
  const opAxB = `× (${aDisplay}) + (${bDisplay})`;

  for (let oddIdx = 0; oddIdx < sequence.length; oddIdx++) {
    // Apply Ax + b
    cur = pairAdd(pairMul(A, cur, bigW), b);
    cycle.push({ pair: { ...cur }, type: 'ax+b', op: opAxB });

    // ÷2 steps
    const evens = sequence[oddIdx];
    for (let e = 0; e < evens; e++) {
      cur = pairDivInt(cur, 2n);
      cycle.push({ pair: { ...cur }, type: 'div', op: '÷ 2' });
    }
  }

  return cycle;
}

// ─── State ───────────────────────────────────────────────────────────────────

let sequence  = [2, 2];
let editingIndex = null;

// ─── DOM helpers ─────────────────────────────────────────────────────────────

function qs(sel) { return document.querySelector(sel); }
function showError(msg) { qs('#error-msg').textContent = msg; }
function clearError() { showError(''); }

// ─── Sequence tags (identical to collatz page) ────────────────────────────────

function renderTags() {
  const container = qs('#sequence-tags');
  container.innerHTML = '';

  sequence.forEach((val, i) => {
    const tag = document.createElement('div');
    tag.className = 'seq-tag';
    tag.dataset.index = i;

    if (editingIndex === i) {
      tag.classList.add('is-editing');
      tag.innerHTML = `
        <span class="seq-tag__index">${i + 1}</span>
        <input class="seq-tag__edit-input" type="number" value="${val}" min="0" step="1" />
        <button class="seq-tag__remove" data-index="${i}" title="Remove">✕</button>
      `;
      const inp = tag.querySelector('.seq-tag__edit-input');
      const commitEdit = () => {
        const n = parseInt(inp.value, 10);
        if (!isNaN(n) && n >= 0) sequence[i] = n;
        editingIndex = null;
        renderTags();
      };
      inp.addEventListener('blur', commitEdit);
      inp.addEventListener('keydown', e => {
        if (e.key === 'Enter') inp.blur();
        if (e.key === 'Escape') { editingIndex = null; renderTags(); }
      });
      requestAnimationFrame(() => { inp.focus(); inp.select(); });
    } else {
      tag.innerHTML = `
        <span class="seq-tag__index">${i + 1}</span>
        <span class="seq-tag__val">${val}</span>
        <span class="seq-tag__edit-hint">click to edit</span>
        <button class="seq-tag__remove" data-index="${i}" title="Remove">✕</button>
      `;
      tag.querySelector('.seq-tag__val').addEventListener('click', () => { editingIndex = i; renderTags(); });
      tag.querySelector('.seq-tag__edit-hint').addEventListener('click', () => { editingIndex = i; renderTags(); });
    }

    tag.querySelector('.seq-tag__remove').addEventListener('click', e => {
      e.stopPropagation();
      editingIndex = null;
      sequence.splice(i, 1);
      renderTags();
    });

    container.appendChild(tag);
  });
}

// ─── Summary banner ───────────────────────────────────────────────────────────

function pairToHtml(uFmt, vFmt, W, uAttr, vAttr, uClass, vClass) {
  const vSign = vFmt.text.startsWith('-') ? ' − ' : ' + ';
  const vAbs  = vFmt.text.startsWith('-') ? vFmt.text.slice(1) : vFmt.text;
  const sqrt  = sqrtLabel(W);
  return `<span class="${uClass} ${uFmt.isLong ? 'is-long' : ''}" ${uAttr}>${escapeHtml(uFmt.text)}</span>${escapeHtml(vSign)}<span class="${vClass} ${vFmt.isLong ? 'is-long' : ''}" ${vAttr}>${escapeHtml(vAbs)}</span><span class="${vClass}">${sqrt}</span>`;
}

function renderSummary({ A, W, b, start }) {
  const el = qs('#cycle-summary');

  const aVSign = A.v < 0n ? ' − ' : ' + ';
  const aVAbs  = bigAbs(A.v);
  const sqrt   = sqrtLabel(W);
  const aStr   = `<span class="summary-val">${escapeHtml(A.u.toString())}${aVSign}${aVAbs}${sqrt}</span>`;

  const buFmt = fmtSummaryN(b.u, 10);
  const bvFmt = fmtSummaryN(b.v, 10);
  const suFmt = fmtSummaryN(start.u, 10);
  const svFmt = fmtSummaryN(start.v, 10);

  const buAttr = buFmt.isLong ? `data-full="${escapeAttr(fmtFull(b.u))}" data-label="b (x) · ${digitCount(b.u)} digits"` : '';
  const bvAttr = bvFmt.isLong ? `data-full="${escapeAttr(fmtFull(b.v))}" data-label="b (y) · ${digitCount(b.v)} digits"` : '';
  const suAttr = suFmt.isLong ? `data-full="${escapeAttr(fmtFull(start.u))}" data-label="start (x) · ${digitCount(start.u)} digits"` : '';
  const svAttr = svFmt.isLong ? `data-full="${escapeAttr(fmtFull(start.v))}" data-label="start (y) · ${digitCount(start.v)} digits"` : '';

  const bHtml     = pairToHtml(buFmt, bvFmt, W, buAttr, bvAttr, 'summary-val summary-val-b', 'summary-val summary-val-b');
  const startHtml = pairToHtml(suFmt, svFmt, W, suAttr, svAttr, 'summary-val summary-val-start', 'summary-val summary-val-start');

  el.innerHTML = `
    <div class="summary-title">The Collatz algorithm for your loop is:</div>
    <ul class="summary-rules">
      <li>Multiply by ${aStr} and add ${bHtml} when the number is odd</li>
      <li>Divide by <span class="summary-val">2</span> when the number is even</li>
      <li>The cycle starts at ${startHtml}</li>
    </ul>
  `;
}

// ─── Detail table ─────────────────────────────────────────────────────────────

function renderDetailTable(cycleSteps, start, W) {
  const tbody = qs('#detail-tbody');
  tbody.innerHTML = '';

  function makePairCell(pair, W) {
    const uFull   = fmtFull(pair.u);
    const vAbs    = bigAbs(pair.v);
    const vAbsFull = fmtFull(vAbs);
    const uLong   = uFull.length > 16;
    const vAbsLong = vAbsFull.length > 16;
    const uDisplay = uLong    ? uFull.slice(0,8)    + '…' + uFull.slice(-5)    : uFull;
    const vDisplay = vAbsLong ? vAbsFull.slice(0,8) + '…' + vAbsFull.slice(-5) : vAbsFull;
    const sign  = pair.v < 0n ? ' − ' : ' + ';
    const sqrt  = sqrtLabel(W);
    const uAttr = uLong    ? `data-full="${escapeAttr(uFull)}"    data-label="x · ${digitCount(pair.u)} digits"` : '';
    const vAttr = vAbsLong ? `data-full="${escapeAttr(vAbsFull)}" data-label="y · ${digitCount(vAbs)} digits"` : '';
    return `<span class="pair-u" ${uAttr}>${escapeHtml(uDisplay)}</span><span class="pair-op">${sign}</span><span class="pair-v" ${vAttr}>${escapeHtml(vDisplay)}</span><span class="pair-sqrt">${sqrt}</span>`;
  }

  function makeRow(idx, rowClass, opClass, opLabel, pair) {
    const tr = document.createElement('tr');
    tr.className = rowClass;
    tr.innerHTML = `
      <td class="td-index">${idx}</td>
      <td class="${opClass}">${escapeHtml(opLabel)}</td>
      <td class="td-val-pair">${makePairCell(pair, W)}</td>
      <td class="td-digits">${digitCount(pair.u)}</td>
    `;
    tbody.appendChild(tr);
  }

  // Start row (purple)
  makeRow(0, 'row--start', 'td-op-start', 'start', start);

  const lastIdx = cycleSteps.length - 1;
  cycleSteps.forEach((step, idx) => {
    // The value immediately before an ax+b step is an odd input → orange
    // That's the last div of each segment, or start — but start is already purple.
    // So: div steps whose next step is ax+b (or whose idx === lastIdx) get orange,
    // except the very last div which closes the loop → purple.
    const isLastStep = idx === lastIdx;
    const nextStep   = cycleSteps[idx + 1];
    const isOddInput = step.type === 'div' && !isLastStep && nextStep && nextStep.type === 'ax+b';
    const isEnd      = step.type === 'div' && isLastStep;

    const rowClass = isEnd      ? 'row--end'
                   : isOddInput ? 'row--odd-input'
                   :              '';

    const opClass  = step.type === 'ax+b' ? 'td-op-odd' : 'td-op-even';

    makeRow(idx + 1, rowClass, opClass, step.op, step.pair);
  });
}

// ─── Tooltip ─────────────────────────────────────────────────────────────────

function initTooltip() {
  const tooltip  = qs('#num-tooltip');
  const closeBtn = tooltip.querySelector('.num-tooltip__close');
  let pinned = false, currentTarget = null;

  function showFor(target, e) {
    tooltip.querySelector('.num-tooltip__label').textContent = target.dataset.label || 'Full value';
    tooltip.querySelector('.num-tooltip__full').textContent  = target.dataset.full;
    tooltip.classList.add('visible');
    if (e) positionTooltip(e, tooltip);
  }
  function hide() { if (!pinned) { tooltip.classList.remove('visible'); currentTarget = null; } }
  function pin(target, e) { pinned = true; currentTarget = target; showFor(target, e); tooltip.classList.add('pinned'); }
  function unpin() { pinned = false; tooltip.classList.remove('pinned', 'visible'); currentTarget = null; }

  document.addEventListener('mousemove', e => {
    if (pinned) return;
    const t = e.target.closest('[data-full]');
    if (t) { currentTarget = t; showFor(t, e); } else hide();
  });
  document.addEventListener('click', e => {
    if (e.target.closest('.num-tooltip__close')) { unpin(); return; }
    const t = e.target.closest('[data-full]');
    if (t) { if (pinned && currentTarget === t) unpin(); else pin(t, e); return; }
    if (pinned) unpin();
  });
  closeBtn.addEventListener('click', unpin);
  document.addEventListener('scroll', () => { if (!pinned) hide(); }, { passive: true });
}

function positionTooltip(e, tooltip) {
  const pad = 16;
  const tw  = Math.min(tooltip.offsetWidth || 340, window.innerWidth - pad * 2);
  const th  = tooltip.offsetHeight || 120;
  let x = e.clientX + pad, y = e.clientY + pad;
  if (x + tw > window.innerWidth  - pad) x = Math.max(pad, e.clientX - tw - pad);
  if (y + th > window.innerHeight - pad) y = Math.max(pad, e.clientY - th - pad);
  tooltip.style.left = x + 'px';
  tooltip.style.top  = y + 'px';
}

// ─── Escape helpers ───────────────────────────────────────────────────────────

function escapeAttr(s) {
  return String(s).replace(/&/g,'&amp;').replace(/"/g,'&quot;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
}
function escapeHtml(s) {
  return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
}

// ─── Compute ──────────────────────────────────────────────────────────────────

function compute() {
  clearError();

  const U = parseInt(qs('#mul-u').value, 10);
  const V = parseInt(qs('#mul-v').value, 10);
  const W = parseInt(qs('#mul-w').value, 10);

  if (isNaN(U) || isNaN(V))  { showError('x and y must be integers.'); return; }
  if (isNaN(W))               { showError('z must be an integer.'); return; }
  if (U === 0 && V === 0)    { showError('Multiplier cannot be zero (both x and y are 0).'); return; }
  if (U === 0 && W === 0)    { showError('Multiplier cannot be zero (x is 0 and z is 0 makes y√z = 0).'); return; }
  if (sequence.length === 0)  { showError('Add at least one step.'); return; }

  const reduce = qs('#reduce-checkbox').checked;

  let result;
  try {
    result = computeCollatzIrrational(U, V, W, sequence, reduce);
  } catch (err) {
    showError(err.message);
    return;
  }

  const { b, start, cycleSteps } = result;

  // Update empty-state formula
  const emptyA = qs('#empty-A');
  const emptyB = qs('#empty-B');
  if (emptyA) {
    const vSign = V < 0 ? ' − ' : ' + ';
    const vAbs  = Math.abs(V);
    emptyA.textContent = `${U}${vSign}${vAbs}${sqrtLabel(W)}`;
  }
  if (emptyB) {
    const bStr = `${fmtShort(b.u, 6)} + ${fmtShort(b.v, 6)}${sqrtLabel(W)}`;
    emptyB.textContent = bStr;
    delete emptyB.dataset.full;
    emptyB.classList.remove('is-long');
  }

  qs('#results-empty').hidden = true;
  qs('#results-content').hidden = false;

  renderSummary(result);
  renderDetailTable(cycleSteps, start, W);
}

// ─── Init ─────────────────────────────────────────────────────────────────────

function init() {
  // Theme
  const themeBtns = document.querySelectorAll('.theme-btn');
  const savedTheme = localStorage.getItem('cl-theme') || 'dark';
  document.documentElement.dataset.theme = savedTheme;
  themeBtns.forEach(btn => {
    btn.classList.toggle('active', btn.dataset.theme === savedTheme);
    btn.addEventListener('click', () => {
      const t = btn.dataset.theme;
      document.documentElement.dataset.theme = t;
      localStorage.setItem('cl-theme', t);
      themeBtns.forEach(b => b.classList.toggle('active', b.dataset.theme === t));
    });
  });

  // Add step
  function addValue() {
    const inp = qs('#new-val');
    const n   = parseInt(inp.value, 10);
    if (isNaN(n) || n < 0) { showError('Value must be a non-negative integer.'); return; }
    clearError();
    editingIndex = null;
    sequence.push(n);
    renderTags();
    inp.value = '';
    inp.focus();
  }

  qs('#add-btn').addEventListener('click', addValue);
  qs('#new-val').addEventListener('keydown', e => { if (e.key === 'Enter') addValue(); });

  qs('#compute-btn').addEventListener('click', compute);
  document.addEventListener('keydown', e => {
    if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') compute();
  });

  initTooltip();
  renderTags();
  compute();
}

document.addEventListener('DOMContentLoaded', init);
