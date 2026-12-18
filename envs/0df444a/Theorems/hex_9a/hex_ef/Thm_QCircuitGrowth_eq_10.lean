-- Prove2me | Theorems.hex_9a.hex_ef.Thm_QCircuitGrowth_eq_10
-- name    : QCircuitGrowth.eq_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:43.221041+00:00
-- url     : https://prove2.me/theorems/9aefdf53-d2cf-5dd2-bbe1-de4fcb205e40
-- title:
--   Eq. (10) — $d(s)\le15s$ and $d(\lfloor ck\rfloor)<d^B(k)$ for $1\le k\le2^{2n}$ (corrected: $k\ge1$)
-- statement:
--   1. For every $n$ and every $s\ge0$,
--   $$d(s)\le 15\,s.$$
--   2. There is a constant $c>0$ such that for every $n\ge2$, every architecture $B$ whose one-block set $U^B(1)$ contains all two-qubit gates, and every $1\le k\le 2^{2n}$,
--   $$d(\lfloor ck\rfloor)<d^B(k).$$
--
--   At step $k$, the "short-cut" gates of complexity at most $\lfloor ck\rfloor$ thus form a subdimensional part of $U^B(k)$.
--
--   Differences from the source:
--   - correction: for all k ≤ 2^{2n} → for all k with 1 ≤ k ≤ 2^{2n}; reason: boundary convention: r = ⌊log₂ k⌋ is undefined at k = 0, and at k = 0 the claim fails (U^B(0) = {𝟙}, so d^B(0) = 0 and C(F_0) = 0 = ⌊c·0⌋); the paper's k counts blocks, so k ≥ 1 is the intended domain; excluded case: k = 0 only
--   - reading: 'd^B(k) > 15 (c_2 k/15) ≥ d(⌊ck⌋)', c a constant (implicitly c = c_2/15) → ∃ c > 0, quantified before n, B and k, with d(⌊ck⌋) < d^B(k); reason: the displayed chain gives this conclusion with c = c_2/15; any absolute constant is the claim
--   - reading: n-qubit gates built from two-qubit gates; 'as long as U^B(1) contains all two-qubit gates'; 'c (and c_1, c_2) is a constant' → hypotheses 2 ≤ n and TwoQubitGates n ⊆ U^B(1); the constant is quantified before n, B and k; reason: the standing assumptions of Section III (p. 2); a constant depending on n or B would make 'linear growth' vacuous
--   - encoding: ⌊ck⌋ → Nat.floor (c·k); reason: c k ≥ 0, so the natural floor is the integer floor
--   - encoding: semialgebraic dimension of a set A ⊆ SU(2^n) → Krull dimension of ℝ[X]/I(A), I(A) the real polynomials in the real and imaginary parts of the entries vanishing on A, valued in WithBot ℕ∞; reason: this is the dimension of a semialgebraic set (Bochnak–Coste–Roy, Def. 2.8.1) and equals the dimension of its Zariski closure, as the paper notes citing [5]; same values
--   - generalization: n-qubit gates built from two-qubit gates, so n ≥ 2 (standing assumption, p. 1) → part (a) for every n ∈ ℕ (part (b) keeps 2 ≤ n); reason: for n ≤ 1 there are no two-qubit gates, every architecture has no slots and U^B(k) = U(0) = {𝟙}; the statement holds there as well and specializes to the source for n ≥ 2
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Eq. (10), p. 2

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

namespace QCircuitGrowth

/-- Eq. (10) (arXiv:2205.05668v1, p. 2). (a) `d(s) ≤ 15 s` for every `s`; (b) there is a constant
`c > 0` such that for every `n ≥ 2`, every architecture `B` with all two-qubit gates in `U^B(1)`
and every `1 ≤ k ≤ 2^{2n}`, `d(⌊c k⌋) < d^B(k)`: the gates of complexity at most `⌊ck⌋` are
subdimensional in `U^B(k)`. -/
theorem eq_10 :
    (∀ n s : ℕ, dimU n s ≤ ((15 * s : ℕ) : WithBot ℕ∞)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ B : Architecture n, TwoQubitGates n ⊆ UB B 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (2 * n) → dimU n ⌊c * k⌋₊ < dimB B k) := by sorry

end QCircuitGrowth
