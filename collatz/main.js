// ─── BigInt utilities ────────────────────────────────────────────────────────

function bigPow(base, exp) {
  if (exp === 0) return 1n;
  let result = 1n;
  let b = BigInt(base);
  let e = BigInt(exp);
  while (e > 0n) {
    if (e & 1n) result *= b;
    b *= b;
    e >>= 1n;
  }
  return result;
}

function bigAbs(n) { return n < 0n ? -n : n; }

function bigGcd(a, b) {
  a = bigAbs(a);
  b = bigAbs(b);
  while (b > 0n) { [a, b] = [b, a % b]; }
  return a;
}

function digitCount(n) {
  const s = n.toString();
  return s.startsWith('-') ? s.length - 1 : s.length;
}

function fmtFull(n) { return n.toString(); }

/**
 * Short display: show up to maxLen chars, then truncate with digit count badge.
 * Returns plain text (no HTML) — used where we need a string.
 */
function fmtShort(n, maxLen = 16) {
  const s = n.toString();
  if (s.length <= maxLen) return s;
  const neg = s.startsWith('-');
  const digits = neg ? s.slice(1) : s;
  const prefix = neg ? '-' : '';
  const half = Math.floor((maxLen - 2) / 2);
  return `${prefix}${digits.slice(0, half)}…${digits.slice(-half)}`;
}

/**
 * For inline summary text — show first N chars + digit count if long.
 */
function fmtSummary(n, maxLen = 12) {
  const s = n.toString();
  if (s.length <= maxLen) return { text: s, isLong: false };
  const short = fmtShort(n, maxLen);
  return { text: short + ` [${digitCount(n)}d]`, isLong: true };
}

// ─── Cumulative sum ──────────────────────────────────────────────────────────

function cumSum(arr) {
  const out = [0];
  for (let i = 0; i < arr.length; i++) out.push(out[i] + arr[i]);
  return out;
}

// ─── Core computation ────────────────────────────────────────────────────────

function computeCycle(A, sequence, reduce) {
  const L = sequence.length;
  const cum = cumSum(sequence);
  const lastCum = cum[cum.length - 1];

  const bigA = BigInt(A);

  // b = 2^(lastCum) - A^L
  const X = bigPow(2, lastCum);
  const Y = bigPow(A, L);
  let b = X - Y;

  // start = sum of 2^cum[i] * A^(L-1-i) for i in 0..L-1
  const cumNoLast = cum.slice(0, L);
  let start = 0n;
  for (let i = 0; i < cumNoLast.length; i++) {
    start += bigPow(2, cumNoLast[i]) * bigPow(A, L - 1 - i);
  }

  // Build cycle: start is odd, apply ×A+b first, then evens
  const steps = [];
  let cur = start;
  steps.push({ val: cur, type: 'start', op: 'start' });

  for (let oddIdx = 0; oddIdx < L; oddIdx++) {
    cur = bigA * cur + b;
    steps.push({ val: cur, type: 'odd', op: '' });

    const evens = sequence[oddIdx];
    for (let e = 0; e < evens; e++) {
      cur = cur / 2n;
      steps.push({ val: cur, type: 'even', op: '÷ 2' });
    }
  }

  let gcdUsed = 1n;
  if (reduce) {
    // Compute GCD of the values fed INTO the odd operation (start + even-step results
    // immediately before an odd step). Skip even steps that don't feed into an odd op,
    // and skip the odd-step outputs themselves. Bail early if GCD drops to 1.
    let g = 0n;
    for (let i = 0; i < steps.length; i++) {
      const next = steps[i + 1];
      if (steps[i].type !== 'even' && steps[i].type !== 'start') continue;
      if (!next || next.type !== 'odd') continue;
      g = g === 0n ? steps[i].val : bigGcd(g, steps[i].val);
      if (g === 1n) break;
    }
    // Also include the start node itself (it is the first odd input)
    if (g === 0n) g = start;
    else g = bigGcd(g, start);

    // Only reduce if g > 1 AND g evenly divides b (otherwise the reduced
    // recurrence would produce non-integers)
    if (g > 1n && b % g === 0n) {
      start = start / g;
      b = b / g;
      gcdUsed = g;
      // Rebuild steps with reduced values
      steps.length = 0;
      let cur = start;
      steps.push({ val: cur, type: 'start', op: 'start' });
      for (let oddIdx = 0; oddIdx < L; oddIdx++) {
        cur = bigA * cur + b;
        steps.push({ val: cur, type: 'odd', op: '' });
        const evens = sequence[oddIdx];
        for (let e = 0; e < evens; e++) {
          cur = cur / 2n;
          steps.push({ val: cur, type: 'even', op: '÷ 2' });
        }
      }
    }
  }

  const cycleCloses = steps[steps.length - 1].val === start;

  // Now b is final — update all odd-step op labels with actual A and b values
  const bDisplay = fmtShort(b, 10);
  for (const step of steps) {
    if (step.type === 'odd') step.op = `× ${A} + ${bDisplay}`;
  }

  return { start, b, L, lastCum, steps, cycleCloses, A, gcdUsed, sequence };
}

// ─── State ───────────────────────────────────────────────────────────────────

let sequence = [2, 2];
let editingIndex = null; // which tag is being edited

// ─── DOM helpers ─────────────────────────────────────────────────────────────

function qs(sel) { return document.querySelector(sel); }

function showError(msg) {
  const el = qs('#error-msg');
  el.textContent = msg;
}
function clearError() { showError(''); }

// ─── Sequence tags (with inline edit) ────────────────────────────────────────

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
        <button class="seq-tag__remove" data-index="${i}" title="Remove" aria-label="Remove">✕</button>
      `;

      const inp = tag.querySelector('.seq-tag__edit-input');

      const commitEdit = () => {
        const raw = inp.value.trim();
        const n = parseInt(raw, 10);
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
        <button class="seq-tag__remove" data-index="${i}" title="Remove" aria-label="Remove ${val}">✕</button>
      `;

      tag.querySelector('.seq-tag__val').addEventListener('click', () => {
        editingIndex = i;
        renderTags();
      });
      tag.querySelector('.seq-tag__edit-hint').addEventListener('click', () => {
        editingIndex = i;
        renderTags();
      });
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

// ─── 2-adic valuation ────────────────────────────────────────────────────────

// How many times does 2 divide n? (v₂(n))
function v2(n) {
  if (n === 0) return Infinity;
  let count = 0;
  let abs = Math.abs(n);
  while (abs % 2 === 0) { abs >>= 1; count++; }
  return count;
}

// Returns true if the sequence may cause an odd operation on an even number.
// This happens when any step count <= v2(A), UNLESS all step counts are equal.
function hasParityWarning(A, sequence) {
  const threshold = v2(A);  // step count must be > this to stay odd
  const allSame = sequence.every(s => s === sequence[0]);
  if (allSame) return false;
  return sequence.some(s => s <= threshold);
}

// ─── Cycle summary banner ─────────────────────────────────────────────────────

function renderSummary({ A, b, start, sequence }) {
  const el = qs('#cycle-summary');

  const bFmt = fmtSummary(b, 14);
  const startFmt = fmtSummary(start, 14);

  const bAttr = bFmt.isLong ? `data-full="${escapeAttr(fmtFull(b))}" data-label="b · ${digitCount(b)} digits"` : '';
  const startAttr = startFmt.isLong ? `data-full="${escapeAttr(fmtFull(start))}" data-label="start · ${digitCount(start)} digits"` : '';

  const threshold = v2(A);
  const warningHtml = hasParityWarning(A, sequence)
    ? `<li class="summary-warning">There is at least 1 step that has less than or equal to <span class="summary-val">${threshold}</span> even number${threshold !== 1 ? 's' : ''}. An odd number operation will be performed on an even number.</li>`
    : '';

  el.innerHTML = `
    <div class="summary-title">The Collatz algorithm for your loop is:</div>
    <ul class="summary-rules">
      <li>Multiply by <span class="summary-val">${A}</span> and add <span class="summary-val summary-val-b ${bFmt.isLong ? 'is-long' : ''}" ${bAttr}>${escapeHtml(bFmt.text)}</span> when the number is odd</li>
      <li>Divide by <span class="summary-val">2</span> when the number is even</li>
      ${warningHtml}
      <li>The cycle starts at <span class="summary-val summary-val-start ${startFmt.isLong ? 'is-long' : ''}" ${startAttr}>${escapeHtml(startFmt.text)}</span></li>
    </ul>
  `;
}

// ─── Metrics ─────────────────────────────────────────────────────────────────

function renderMetrics({ A, b, start, L, lastCum, steps, gcdUsed }) {
  const grid = qs('#metrics-grid');
  const totalSteps = steps.length - 1;
  const maxDigits = Math.max(...steps.map(s => digitCount(s.val)));

  const bFull = fmtFull(b);
  const startFull = fmtFull(start);

  const cards = [
    {
      label: 'Starting number',
      val: startFull.length > 18 ? `…${startFull.slice(-10)} <small>(${digitCount(start)}d)</small>` : startFull,
      mod: 'purple',
    },
    {
      label: `b = 2^${lastCum} − A^${L}${gcdUsed > 1n ? ` / ${gcdUsed}` : ''}`,
      val: bFull.length > 18 ? `…${bFull.slice(-10)} <small>(${digitCount(b)}d)</small>` : bFull,
      mod: 'amber',
    },
    { label: 'Multiplier A', val: A, mod: '' },
    { label: 'Odd steps', val: L, mod: '' },
    { label: 'Total steps', val: totalSteps, mod: '' },
    { label: 'Max digits', val: maxDigits, mod: 'teal' },
  ];

  grid.innerHTML = cards.map(({ label, val, mod }, i) => `
    <div class="metric-card${mod ? ' metric-card--' + mod : ''}" style="animation-delay:${i * 0.04}s">
      <div class="metric-card__label">${label}</div>
      <div class="metric-card__val">${val}</div>
    </div>
  `).join('');
}

// ─── Detail table ─────────────────────────────────────────────────────────────

function renderDetailTable(steps) {
  const tbody = qs('#detail-tbody');
  tbody.innerHTML = '';
  const lastIdx = steps.length - 1;

  steps.forEach((step, idx) => {
    const full = fmtFull(step.val);
    const digits = digitCount(step.val);
    const isLong = full.length > 30;

    const opClass = step.type === 'start' ? 'td-op-start'
                  : step.type === 'odd'   ? 'td-op-odd'
                  :                         'td-op-even';

    // Value color: purple for first and last, amber for numbers that are about
    // to be fed into Ax+b (i.e. the step immediately before an odd operation),
    // white for all other even-step results.
    const nextStep = steps[idx + 1];
    const isOddInput = nextStep && nextStep.type === 'odd';
    const valClass = (idx === 0 || idx === lastIdx) ? 'td-val td-val--start'
                   : isOddInput                     ? 'td-val td-val--odd'
                   :                                   'td-val';

    const displayVal = isLong
      ? full.slice(0, 14) + '…' + full.slice(-8)
      : full;

    const fullAttr = isLong
      ? `data-full="${escapeAttr(full)}" data-label="Step ${idx} · ${digits} digits"`
      : '';

    const tr = document.createElement('tr');
    tr.innerHTML = `
      <td class="td-index">${idx}</td>
      <td class="${opClass}">${idx === 0 ? 'start' : escapeHtml(step.op)}</td>
      <td class="${valClass}" ${fullAttr}>${escapeHtml(displayVal)}</td>
      <td class="td-digits">${digits}</td>
    `;
    tbody.appendChild(tr);
  });
}

// ─── Tooltip ─────────────────────────────────────────────────────────────────

function initTooltip() {
  const tooltip = qs('#num-tooltip');
  const closeBtn = tooltip.querySelector('.num-tooltip__close');
  let pinned = false;
  let currentTarget = null;

  function showFor(target, e) {
    const full = target.dataset.full;
    const label = target.dataset.label || 'Full value';
    tooltip.querySelector('.num-tooltip__label').textContent = label;
    tooltip.querySelector('.num-tooltip__full').textContent = full;
    tooltip.classList.add('visible');
    if (e) positionTooltip(e, tooltip);
  }

  function hide() {
    if (pinned) return;
    tooltip.classList.remove('visible');
    currentTarget = null;
  }

  function pin(target, e) {
    pinned = true;
    currentTarget = target;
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
    if (target) {
      currentTarget = target;
      showFor(target, e);
    } else {
      hide();
    }
  });

  document.addEventListener('click', e => {
    // Click the close button
    if (e.target.closest('.num-tooltip__close')) {
      unpin();
      return;
    }
    // Click on a [data-full] element — pin it
    const target = e.target.closest('[data-full]');
    if (target) {
      if (pinned && currentTarget === target) {
        unpin();
      } else {
        pin(target, e);
      }
      return;
    }
    // Click anywhere else — unpin
    if (pinned) unpin();
  });

  closeBtn.addEventListener('click', unpin);

  document.addEventListener('scroll', () => { if (!pinned) hide(); }, { passive: true });
}

function positionTooltip(e, tooltip) {
  const pad = 16;
  const tw = Math.min(tooltip.offsetWidth || 340, window.innerWidth - pad * 2);
  const th = tooltip.offsetHeight || 120;
  let x = e.clientX + pad;
  let y = e.clientY + pad;
  if (x + tw > window.innerWidth - pad) x = Math.max(pad, e.clientX - tw - pad);
  if (y + th > window.innerHeight - pad) y = Math.max(pad, e.clientY - th - pad);
  tooltip.style.left = x + 'px';
  tooltip.style.top  = y + 'px';
}

// ─── Escape helpers ──────────────────────────────────────────────────────────

function escapeAttr(s) {
  return s.replace(/&/g,'&amp;').replace(/"/g,'&quot;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
}
function escapeHtml(s) {
  return s.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
}

// ─── Main compute ─────────────────────────────────────────────────────────────

function compute() {
  clearError();

  const A = parseInt(qs('#multiplier').value, 10);
  if (isNaN(A) || A === 0) { showError('A must be a non-zero integer.'); return; }
  if (sequence.length === 0) { showError('Add at least one value to the sequence.'); return; }

  const reduce = qs('#reduce-checkbox').checked;

  let result;
  try {
    result = computeCycle(A, sequence, reduce);
  } catch (err) {
    showError('Computation error: ' + err.message);
    return;
  }

  const { steps, b, start } = result;

  // Update the big formula with computed A and b
  const emptyA = qs('#empty-A');
  const emptyB = qs('#empty-B');
  if (emptyA) emptyA.textContent = A;
  if (emptyB) {
    const bFull = fmtFull(b);
    const bShort = fmtShort(b, 10);
    emptyB.textContent = bShort;
    if (bFull !== bShort) {
      emptyB.dataset.full = bFull;
      emptyB.dataset.label = `b · ${digitCount(b)} digits`;
      emptyB.classList.add('is-long');
    } else {
      delete emptyB.dataset.full;
      delete emptyB.dataset.label;
      emptyB.classList.remove('is-long');
    }
  }

  qs('#results-empty').hidden = true;
  qs('#results-content').hidden = false;

  renderSummary(result);
  renderDetailTable(steps);
}

// ─── Event wiring ─────────────────────────────────────────────────────────────

function init() {
  // Theme toggle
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

  // Add value
  function addValue() {
    const inp = qs('#new-val');
    const raw = inp.value.trim();
    if (raw === '') { showError('Enter a value.'); return; }
    const n = parseInt(raw, 10);
    if (isNaN(n) || n < 0) { showError('Value must be a non-negative integer.'); return; }
    clearError();
    editingIndex = null;
    sequence.push(n);
    renderTags();
    inp.value = '';
    inp.focus();
  }

  // Live-update empty state formula when A changes
  function updateEmptyFormula() {
    const A = parseInt(qs('#multiplier').value, 10);
    const emptyA = qs('#empty-A');
    const emptyB = qs('#empty-B');
    if (!emptyA || !emptyB) return;
    if (!isNaN(A) && A !== 0) emptyA.textContent = A;
    // Compute b for current sequence if possible
    if (sequence.length > 0 && !isNaN(A) && A !== 0) {
      try {
        const res = computeCycle(A, sequence, qs('#reduce-checkbox').checked);
        emptyB.textContent = fmtShort(res.b, 10);
      } catch (_) {}
    }
  }

  qs('#add-btn').addEventListener('click', addValue);
  qs('#new-val').addEventListener('keydown', e => {
    if (e.key === 'Enter') addValue();
  });

  // Multiplier steppers (skip 0)
  qs('#increment').addEventListener('click', () => {
    const inp = qs('#multiplier');
    const v = parseInt(inp.value, 10) || 0;
    inp.value = v === -1 ? 1 : v + 1;
  });
  qs('#decrement').addEventListener('click', () => {
    const inp = qs('#multiplier');
    const v = parseInt(inp.value, 10) || 0;
    inp.value = v === 1 ? -1 : v - 1;
  });

  // Compute
  qs('#compute-btn').addEventListener('click', compute);
  document.addEventListener('keydown', e => {
    if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') compute();
  });

  initTooltip();
  renderTags();
  compute();
}

document.addEventListener('DOMContentLoaded', init);
