-- Prove2me | Theorems.hex_80.hex_75.Thm_IntMul_Kappa_near_sqrt_log_fixed
-- name    : IntMul.Kappa.near_sqrt_log_fixed
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-11-30T19:09:02.35762+00:00
-- url     : https://prove2.me/theorems/8075d752-1b08-519a-a1b0-1d0194c273ce
-- title:
--   Multiplication at a fixed exponent $\theta>1/2$
-- statement:
--   **Theorem 5.1 (Multiplication at a fixed exponent).** Fix a real exponent $\theta>1/2$. There is a deterministic multitape Turing machine, with a fixed finite alphabet and a fixed number of one-dimensional tapes, that computes the exact product of every pair of $n$-bit integers for every $n\ge1$. Its worst-case running time is $O(n(\lg n)^\theta)$, where $\lg n=\max(\lceil\log_2 n\rceil,1)$: there are constants $C>0$ and $n_0$ such that, for every $n\ge n_0$ and all $n$-bit inputs $x,y$, the machine halts with output $\operatorname{bin}_{2n}(\operatorname{val}x\cdot\operatorname{val}y)$ within $C\,n\,(\lg n)^\theta$ steps.
--
--   This is the fixed-exponent form of Theorem 5.1 of the November 24, 2026 OpenAI preprint, with the paper's $(1+\log n)^\theta$ replaced by the equivalent $(\lg n)^\theta$. The target theorem `IntMul.Kappa.near_sqrt_log_machine` is the case $\theta=10001/20000$; the extra factor $(\log\lg n+1)^A$ in the target is set to $1$.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, November 24, 2026, commit 92b516ef8e2abf66c3db7aa31438d3010bc7956f, Theorem 5.1 (Multiplication at a fixed exponent), p. 20; the paper's log is base 2 and lg n = max(ceil(log2 n),1). https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

namespace IntMul.Kappa

/-- Theorem 5.1 of the November 24, 2026 OpenAI preprint
*The logarithmic exponent of integer multiplication on tapes*: for every fixed
exponent `θ > 1/2` there is one deterministic multitape machine that computes
the exact product of every pair of `n`-bit integers and runs in time
`O(n (lg n)^θ)`. -/
theorem near_sqrt_log_fixed (θ : ℝ) (hθ : (1 / 2 : ℝ) < θ) :
    ∃ (M : MultitapeTM) (C : ℝ) (n₀ : ℕ),
      0 < C ∧
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, MultipliesAt M n T) ∧
      (∀ n : ℕ, n₀ ≤ n →
        MultipliesAt M n (C * (n : ℝ) * (lg n : ℝ) ^ θ)) := by
  sorry

end IntMul.Kappa
