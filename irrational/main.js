// ─── Pair arithmetic: numbers of the form u + v√w ────────────────────────────
// Represented as { u: BigInt, v: BigInt }, w is a global fixed BigInt.
//
// All operations keep numbers in exact integer-pair form.
// w is never evaluated as a float.

function pairMul(a, b, w) {
  // (a.u + a.v√w)(b.u + b.v√w) = (a.u·b.u + a.v·b.v·w) + (a.u·b.v + a.v·b.u)√w
  return {
    u: a.u * b.u + a.v * b.v * w,
    v: a.u * b.v + a.v * b.u,
  };
}

function pairAdd(a, b) {
  return { u: a.u + b.u, v: a.v + b.v };
}

function pairSub(a, b) {
  return { u: a.u - b.u, v: a.v - b.v };
}

function pairScale(a, k) {
  // multiply pair by plain BigInt scalar
  return { u: a.u * k, v: a.v * k };
}

function pairDivScalar(a, k) {
  // divide pair by plain BigInt scalar — both u and v must be divisible
  if (a.u % k !== 0n || a.v % k !== 0n) {
    throw new Error(
      `Division not exact: (${a.u} + ${a.v}√w) ÷ ${k}. ` +
      `Check that your step divisors are compatible with the sequence.`
    );
  }
  return { u: a.u / k, v: a.v / k };
}

// Raise A (a pair) to integer power n, using w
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

// ─── BigInt utilities ─────────────────────────────────────────────────────────

function bigAbs(n) { return n < 0n ? -n : n; }

function bigGcd(a, b) {
  a = bigAbs(a); b = bigAbs(b);
  while (b > 0n) { [a, b] = [b, a % b]; }
  return a;
}

// GCD of two pairs — GCD of their u and v components
function pairGcd(a, b) {
  const gu = bigGcd(bigAbs(a.u), bigAbs(b.u));
  const gv = bigGcd(bigAbs(a.v), bigAbs(b.v));
  return bigGcd(gu === 0n ? bigAbs(a.u) || bigAbs(b.u) : gu,
                gv === 0n ? bigAbs(a.v) || bigAbs(b.v) : gv);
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

// Format a pair for display: "u + v√w" or "u − v√w" etc.
function fmtPairShort(pair, w, maxLen = 12) {
  const uStr = fmtShort(pair.u, maxLen);
  const vAbs = bigAbs(pair.v);
  const vStr = fmtShort(vAbs, maxLen);
  const sign = pair.v < 0n ? ' − ' : ' + ';
  return `${uStr}${sign}${vStr}√${w}`;
}

// ─── Core computation ─────────────────────────────────────────────────────────
//
// A = {u: U, v: V}, w = W (all BigInt)
// steps: [{mul, div}] — plain integers, scale the whole pair
//
// M = product of muls, D = product of divs (plain BigInt)
// n = number of steps
//
// A^n = pairPow(A, n, w)
// b = D·{u:1,v:0} − M·A^n  = {u: D − M·A^n.u, v: −M·A^n.v}
//
// start = sum_{i=0}^{n-1} A^(n-1-i) · M · (d_1·…·d_i)/(m_1·…·m_i)
//
// We compute start as rational pair: {uNum, vNum, den}
// keeping a common denominator, reducing each step.

function computeIrrational(U, V, W, steps, reduce) {
  const n = steps.length;
  const bigW = BigInt(W);
  const A = { u: BigInt(U), v: BigInt(V) };

  let M = 1n;
  let D = 1n;
  for (const s of steps) {
    M *= BigInt(s.mul);
    D *= BigInt(s.div);
  }

  const An = pairPow(A, n, bigW);

  // b = {u: D − M·An.u, v: −M·An.v}
  const b = { u: D - M * An.u, v: -M * An.v };

  // Compute start as rational pair: numerator pair / scalar denominator
  // term i: A^(n-1-i) · M · (cumDivProduct / cumMulProduct)
  // accumulated as (uNum + vNum√w) / den

  let uNum = 0n, vNum = 0n, den = 1n;
  let cumDiv = 1n, cumMul = 1n;

  for (let i = 0; i < n; i++) {
    const Apow = pairPow(A, n - 1 - i, bigW);
    // term numerator = A^(n-1-i) · M · cumDiv (all scaled by cumMul in denominator)
    const termU = Apow.u * M * cumDiv;
    const termV = Apow.v * M * cumDiv;
    const termDen = cumMul;

    // add term/termDen to uNum/den, vNum/den
    uNum = uNum * termDen + termU * den;
    vNum = vNum * termDen + termV * den;
    den  = den  * termDen;

    // reduce by GCD of uNum, vNum, den
    const g = bigGcd(bigGcd(bigAbs(uNum), bigAbs(vNum)), bigAbs(den));
    if (g > 1n) { uNum /= g; vNum /= g; den /= g; }

    // update cumulative products
    if (i < n - 1) {
      cumDiv *= BigInt(steps[i].div);
      cumMul *= BigInt(steps[i].mul);
      const g2 = bigGcd(bigAbs(cumDiv), bigAbs(cumMul));
      if (g2 > 1n) { cumDiv /= g2; cumMul /= g2; }
    }
  }

  // Normalise denominator sign
  if (den < 0n) { uNum = -uNum; vNum = -vNum; den = -den; }

  if (den !== 1n || uNum % den !== 0n || vNum % den !== 0n) {
    throw new Error(
      `Starting number is not an exact integer pair ` +
      `(got (${uNum} + ${vNum}√w) / ${den}). ` +
      `Check that your step values are compatible.`
    );
  }

  let start = { u: uNum / den, v: vNum / den };

  const bDisplayU = fmtShort(b.u, 8);
  const bDisplayV = fmtShort(b.v, 8);
  const bDisplay = `${bDisplayU} + ${bDisplayV}${sqrtLabel(W)}`;

  const cycleSteps = buildCycle(A, bigW, b, start, steps, bDisplay, W);

  if (reduce) {
    const oddInputs = [start, ...cycleSteps
      .filter(s => s.type === 'div')
      .slice(0, -1)
      .map(s => s.pair)
    ];

    const pairNorm = p => p.u * p.u - p.v * p.v * bigW;

    let pairDivisor = null;

    // Step 1: try start itself first
    if (start.u !== 0n || start.v !== 0n) {
      if (pairDividesAll(start, oddInputs, bigW) && pairDividesPair(start, b, bigW)) {
        pairDivisor = start;
      }
    }

    // Step 2: norm-GCD search (includes units with norm ±1)
    if (!pairDivisor) {
      const normsToCheck = [...oddInputs, b].map(p => bigAbs(pairNorm(p))).filter(n => n > 0n);
      let normGcd = normsToCheck.length > 0 ? normsToCheck[0] : 0n;
      for (const nn of normsToCheck) normGcd = bigGcd(normGcd, nn);

      const divisors = normGcd > 0n ? getSmallDivisors(normGcd, 10000n) : [1n];
      if (!divisors.includes(1n)) divisors.unshift(1n);

      outer:
      for (const N of divisors) {
        for (const signedN of [N, -N]) {
          const candidates = pairsWithNorm(signedN, bigW);
          for (const cand of candidates) {
            if (cand.v === 0n) continue;
            if (pairDividesAll(cand, oddInputs, bigW) && pairDividesPair(cand, b, bigW)) {
              pairDivisor = cand;
              break outer;
            }
          }
        }
      }
    }

    if (pairDivisor) {
      start = pairDivByPair(start, pairDivisor, bigW);
      const newB = pairDivByPair(b, pairDivisor, bigW);
      const newBDisplayU = fmtShort(newB.u, 8);
      const newBDisplayV = fmtShort(newB.v, 8);
      const newBDisplay = `${newBDisplayU} + ${newBDisplayV}${sqrtLabel(W)}`;
      return {
        start, b: newB, A, W, n, M, D, gcdUsed: pairDivisor, steps,
        cycleSteps: buildCycle(A, bigW, newB, start, steps, newBDisplay, W),
      };
    }

    // Fall back to integer scalar GCD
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
      const newBDisplay = `${newBDisplayU} + ${newBDisplayV}${sqrtLabel(W)}`;
      return {
        start, b: newB, A, W, n, M, D, gcdUsed: g, steps,
        cycleSteps: buildCycle(A, bigW, newB, start, steps, newBDisplay, W),
      };
    }
  }

  return { start, b, A, W, n, M, D, gcdUsed: null, steps, cycleSteps };
}

// ─── Pair GCD helpers (shared) ────────────────────────────────────────────────

function pairDivByPairOrNull(a, d, w) {
  const N = d.u * d.u - d.v * d.v * w;
  if (N === 0n) return null;
  const ru = a.u * d.u - a.v * d.v * w;
  const rv = a.v * d.u - a.u * d.v;
  if (ru % N !== 0n || rv % N !== 0n) return null;
  return { u: ru / N, v: rv / N };
}

function pairDivByPair(a, d, w) {
  const r = pairDivByPairOrNull(a, d, w);
  if (!r) throw new Error('Pair division not exact');
  return r;
}

function pairDividesPair(d, a, w) { return pairDivByPairOrNull(a, d, w) !== null; }
function pairDividesAll(d, pairs, w) { return pairs.every(p => pairDividesPair(d, p, w)); }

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

function pairsWithNorm(N, w) {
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

function bigSqrt(n) {
  if (n < 0n) return -1n;
  if (n === 0n) return 0n;
  let x = BigInt(Math.floor(Math.sqrt(Number(n))));
  while (true) { const x1 = (x + n / x) >> 1n; if (x1 >= x) break; x = x1; }
  return x;
}

function buildCycle(A, bigW, b, start, steps, bDisplay, W) {
  const cycle = [];
  let cur = { ...start };

  // Build A display string
  const aVSign = A.v < 0n ? ' − ' : ' + ';
  const aVAbs = bigAbs(A.v);
  const aDisplay = `${A.u}${aVSign}${aVAbs}${sqrtLabel(W)}`;
  const opLabel = `× (${aDisplay}) + (${bDisplay})`;

  for (let i = 0; i < steps.length; i++) {
    const s = steps[i];

    // Ax + b
    const afterAxB = pairAdd(pairMul(A, cur, bigW), b);
    cycle.push({ pair: afterAxB, type: 'ax+b', op: opLabel });

    // multiply by plain integer
    const afterMul = pairScale(afterAxB, BigInt(s.mul));
    cycle.push({ pair: afterMul, type: 'mul', op: `× ${s.mul}` });

    // divide by plain integer
    const afterDiv = pairDivScalar(afterMul, BigInt(s.div));
    cycle.push({ pair: afterDiv, type: 'div', op: `÷ ${s.div}` });

    cur = afterDiv;
  }

  return cycle;
}

// ─── State ───────────────────────────────────────────────────────────────────

let steps = [
  { mul: 5, div: 2 },
  { mul: 3, div: 2 },
];
let editingIndex = null;

// ─── DOM helpers ─────────────────────────────────────────────────────────────

function qs(sel) { return document.querySelector(sel); }
function showError(msg) { qs('#error-msg').textContent = msg; }
function clearError() { showError(''); }

// ─── Render tags ─────────────────────────────────────────────────────────────

function renderTags() {
  const container = qs('#sequence-tags');
  container.innerHTML = '';

  steps.forEach((step, i) => {
    const tag = document.createElement('div');
    tag.className = 'seq-tag';

    if (editingIndex === i) {
      tag.classList.add('is-editing');
      tag.innerHTML = `
        <span class="seq-tag__index">${i + 1}</span>
        <span class="seq-tag__label">×</span>
        <input class="seq-tag__edit-input" type="number" id="edit-mul-${i}" value="${step.mul}" step="1" style="width:60px;" />
        <span class="seq-tag__sep">÷</span>
        <input class="seq-tag__edit-input" type="number" id="edit-div-${i}" value="${step.div}" step="1" style="width:60px;" />
        <button class="seq-tag__remove" data-index="${i}" title="Remove">✕</button>
      `;

      const commitEdit = () => {
        const m = parseInt(qs(`#edit-mul-${i}`).value, 10);
        const d = parseInt(qs(`#edit-div-${i}`).value, 10);
        if (!isNaN(m) && m !== 0 && !isNaN(d) && d !== 0) {
          steps[i] = { mul: m, div: d };
        }
        editingIndex = null;
        renderTags();
      };

      tag.querySelectorAll('.seq-tag__edit-input').forEach(inp => {
        inp.addEventListener('blur', () => {
          setTimeout(() => {
            if (!tag.contains(document.activeElement)) commitEdit();
          }, 50);
        });
        inp.addEventListener('keydown', e => {
          if (e.key === 'Enter') commitEdit();
          if (e.key === 'Escape') { editingIndex = null; renderTags(); }
        });
      });

      requestAnimationFrame(() => {
        const first = tag.querySelector('.seq-tag__edit-input');
        if (first) { first.focus(); first.select(); }
      });

    } else {
      tag.innerHTML = `
        <span class="seq-tag__index">${i + 1}</span>
        <span class="seq-tag__mul">× ${step.mul}</span>
        <span class="seq-tag__sep">÷</span>
        <span class="seq-tag__div seq-tag__val">${step.div}</span>
        <span class="seq-tag__edit-hint">click to edit</span>
        <button class="seq-tag__remove" data-index="${i}" title="Remove">✕</button>
      `;

      ['seq-tag__mul', 'seq-tag__div', 'seq-tag__edit-hint'].forEach(cls => {
        tag.querySelector('.' + cls).addEventListener('click', () => {
          editingIndex = i; renderTags();
        });
      });
    }

    tag.querySelector('.seq-tag__remove').addEventListener('click', e => {
      e.stopPropagation();
      editingIndex = null;
      steps.splice(i, 1);
      renderTags();
    });

    container.appendChild(tag);
  });
}

// ─── Helper: format the √z part, using i notation when z is negative ─────────

function sqrtLabel(W) {
  if (W < 0) return `√${-W}i`;
  return `√${W}`;
}

// ─── Helper: render a pair as coloured HTML spans ────────────────────────────

function pairToHtml(uFmt, vFmt, W, uAttr, vAttr, uClass, vClass) {
  const vSign = vFmt.text.startsWith('-') ? ' − ' : ' + ';
  const vAbs = vFmt.text.startsWith('-') ? vFmt.text.slice(1) : vFmt.text;
  const sqrt = sqrtLabel(W);
  return `<span class="${uClass} ${uFmt.isLong ? 'is-long' : ''}" ${uAttr}>${escapeHtml(uFmt.text)}</span>${escapeHtml(vSign)}<span class="${vClass} ${vFmt.isLong ? 'is-long' : ''}" ${vAttr}>${escapeHtml(vAbs)}</span><span class="${vClass}">${sqrt}</span>`;
}

// ─── Summary banner ───────────────────────────────────────────────────────────

function renderSummary({ A, W, b, start }) {
  const el = qs('#cycle-summary');

  // Format A display: x + y√z (or √|z|i if z negative), all in amber
  const aVSign = A.v < 0n ? ' − ' : ' + ';
  const aVAbs = bigAbs(A.v);
  const sqrt = sqrtLabel(W);
  const aStr = `<span class="summary-val">${escapeHtml(A.u.toString())}${aVSign}${aVAbs}${sqrt}</span>`;

  const buFmt = fmtSummaryN(b.u, 10);
  const bvFmt = fmtSummaryN(b.v, 10);
  const startUFmt = fmtSummaryN(start.u, 10);
  const startVFmt = fmtSummaryN(start.v, 10);

  const buAttr = buFmt.isLong ? `data-full="${escapeAttr(fmtFull(b.u))}" data-label="b (x) · ${digitCount(b.u)} digits"` : '';
  const bvAttr = bvFmt.isLong ? `data-full="${escapeAttr(fmtFull(b.v))}" data-label="b (y) · ${digitCount(b.v)} digits"` : '';
  const suAttr = startUFmt.isLong ? `data-full="${escapeAttr(fmtFull(start.u))}" data-label="start (x) · ${digitCount(start.u)} digits"` : '';
  const svAttr = startVFmt.isLong ? `data-full="${escapeAttr(fmtFull(start.v))}" data-label="start (y) · ${digitCount(start.v)} digits"` : '';

  const bHtml = pairToHtml(buFmt, bvFmt, W, buAttr, bvAttr, 'summary-val summary-val-b', 'summary-val summary-val-b');
  const startHtml = pairToHtml(startUFmt, startVFmt, W, suAttr, svAttr, 'summary-val summary-val-start', 'summary-val summary-val-start');

  el.innerHTML = `
    <div class="summary-title">The algorithm for your loop is:</div>
    <ul class="summary-rules">
      <li>Multiply by ${aStr} and add ${bHtml}</li>
      <li>Then apply the multiply and divide step for that iteration</li>
      <li>The cycle starts at ${startHtml}</li>
    </ul>
  `;
}

// ─── Detail table ─────────────────────────────────────────────────────────────

function renderDetailTable(cycleSteps, start, W) {
  const tbody = qs('#detail-tbody');
  tbody.innerHTML = '';

  function makePairCell(pair, W) {
    const uFull = fmtFull(pair.u);
    const vFull = fmtFull(pair.v);
    const uLong = uFull.length > 16;
    const vLong = vFull.length > 16;
    const uDisplay = uLong ? uFull.slice(0,8) + '…' + uFull.slice(-5) : uFull;
    const vAbs = bigAbs(pair.v);
    const vAbsFull = fmtFull(vAbs);
    const vAbsLong = vAbsFull.length > 16;
    const vAbsDisplay = vAbsLong ? vAbsFull.slice(0,8) + '…' + vAbsFull.slice(-5) : vAbsFull;

    const sign = pair.v < 0n ? ' − ' : ' + ';
    const sqrt = sqrtLabel(W);

    const uAttr = uLong ? `data-full="${escapeAttr(uFull)}" data-label="x · ${digitCount(pair.u)} digits"` : '';
    const vAttr = vAbsLong ? `data-full="${escapeAttr(vAbsFull)}" data-label="y · ${digitCount(vAbs)} digits"` : '';

    return `<span class="pair-u" ${uAttr}>${escapeHtml(uDisplay)}</span><span class="pair-op">${sign}</span><span class="pair-v" ${vAttr}>${escapeHtml(vAbsDisplay)}</span><span class="pair-sqrt">${sqrt}</span>`;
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

  // Start row
  makeRow(0, 'row--start', 'td-op-start', 'start', start);

  const lastIdx = cycleSteps.length - 1;
  cycleSteps.forEach((step, idx) => {
    const isLastDiv = step.type === 'div' && idx === lastIdx;
    const isOtherDiv = step.type === 'div' && idx !== lastIdx;

    const rowClass = isLastDiv  ? 'row--end'
                   : isOtherDiv ? 'row--odd-input'
                   :              '';

    const opClass = step.type === 'ax+b' ? 'td-op-odd' : 'td-op-even';

    makeRow(idx + 1, rowClass, opClass, step.op, step.pair);
  });
}

// ─── Tooltip ─────────────────────────────────────────────────────────────────

function initTooltip() {
  const tooltip = qs('#num-tooltip');
  const closeBtn = tooltip.querySelector('.num-tooltip__close');
  let pinned = false, currentTarget = null;

  function showFor(target, e) {
    tooltip.querySelector('.num-tooltip__label').textContent = target.dataset.label || 'Full value';
    tooltip.querySelector('.num-tooltip__full').textContent = target.dataset.full;
    tooltip.classList.add('visible');
    if (e) positionTooltip(e, tooltip);
  }

  function hide() { if (!pinned) { tooltip.classList.remove('visible'); currentTarget = null; } }

  function pin(target, e) {
    pinned = true; currentTarget = target;
    showFor(target, e);
    tooltip.classList.add('pinned');
  }

  function unpin() {
    pinned = false;
    tooltip.classList.remove('pinned', 'visible');
    currentTarget = null;
  }

  document.addEventListener('mousemove', e => {
    if (pinned) return;
    const target = e.target.closest('[data-full]');
    if (target) { currentTarget = target; showFor(target, e); } else hide();
  });

  document.addEventListener('click', e => {
    if (e.target.closest('.num-tooltip__close')) { unpin(); return; }
    const target = e.target.closest('[data-full]');
    if (target) {
      if (pinned && currentTarget === target) unpin(); else pin(target, e);
      return;
    }
    if (pinned) unpin();
  });

  closeBtn.addEventListener('click', unpin);
  document.addEventListener('scroll', () => { if (!pinned) hide(); }, { passive: true });
}

function positionTooltip(e, tooltip) {
  const pad = 16;
  const tw = Math.min(tooltip.offsetWidth || 340, window.innerWidth - pad * 2);
  const th = tooltip.offsetHeight || 120;
  let x = e.clientX + pad, y = e.clientY + pad;
  if (x + tw > window.innerWidth - pad) x = Math.max(pad, e.clientX - tw - pad);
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

  if (isNaN(U) || isNaN(V)) { showError('x and y must be integers.'); return; }
  if (isNaN(W))             { showError('z must be an integer.'); return; }
  if (U === 0 && V === 0)   { showError('Multiplier cannot be zero (both x and y are 0).'); return; }
  if (U === 0 && W === 0)   { showError('Multiplier cannot be zero (x is 0 and z is 0 makes y√z = 0).'); return; }
  if (steps.length === 0)   { showError('Add at least one step.'); return; }

  const reduce = qs('#reduce-checkbox').checked;

  let result;
  try {
    result = computeIrrational(U, V, W, steps, reduce);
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
    const vAbs = Math.abs(V);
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
  function addStep() {
    const mulInp = qs('#new-mul');
    const divInp = qs('#new-div');
    const m = parseInt(mulInp.value, 10);
    const d = parseInt(divInp.value, 10);
    if (isNaN(m) || m === 0) { showError('Multiply value must be a non-zero integer.'); return; }
    if (isNaN(d) || d === 0) { showError('Divide value must be a non-zero integer.'); return; }
    clearError();
    editingIndex = null;
    steps.push({ mul: m, div: d });
    renderTags();
    mulInp.value = '1';
    divInp.value = '1';
    mulInp.focus();
  }

  qs('#add-btn').addEventListener('click', addStep);
  [qs('#new-mul'), qs('#new-div')].forEach(inp => {
    inp.addEventListener('keydown', e => { if (e.key === 'Enter') addStep(); });
  });

  qs('#compute-btn').addEventListener('click', compute);
  document.addEventListener('keydown', e => {
    if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') compute();
  });

  initTooltip();
  renderTags();
  compute();
}

document.addEventListener('DOMContentLoaded', init);
