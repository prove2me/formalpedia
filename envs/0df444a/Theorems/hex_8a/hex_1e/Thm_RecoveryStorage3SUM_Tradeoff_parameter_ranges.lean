-- Prove2me | Theorems.hex_8a.hex_1e.Thm_RecoveryStorage3SUM_Tradeoff_parameter_ranges
-- name    : RecoveryStorage3SUM.Tradeoff.parameter_ranges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:39:02.382835+00:00
-- url     : https://prove2.me/theorems/8a1e3529-3248-50a1-acf3-56cf28e317b3
-- title:
--   Section 5.1: $\delta=\frac12-\epsilon$, $t=2\epsilon$ are admissible; exponents $\frac32+\epsilon$ and $2-\epsilon$
-- statement:
--   Admissibility of the parameter choice and the endpoint exponents, from Section 5.1 ('Set $\delta=\frac12-\epsilon$ and $t=2\epsilon$'), p.14, and the discussion after Theorem 1.1, p.2.
--
--   Let $0\le\varepsilon\le\frac12$, and put $\delta=\frac12-\varepsilon$ and $t=2\varepsilon$. Then
--
--   1. the parameters are admissible: $0\le\delta<1$ and $0\le t\le1$;
--   2. the two query-time exponents coincide and the space exponent is as claimed:
--   $$2-\delta=\tfrac32+\varepsilon,\qquad1+\delta+t=\tfrac32+\varepsilon,\qquad2-\tfrac t2=2-\varepsilon;$$
--   3. the exponents lie in $[\frac32,2]$: $\frac32\le\frac32+\varepsilon\le2$ and $\frac32\le2-\varepsilon\le2$.
--
--   Section 3 requires $\delta\in[0,1)$. By Section 5.1 the query time is $\tilde O(n^{2-\delta}+n^{1+\delta+t})$ and the space is $\tilde O(n+n^{2-t/2})$. Item 2 turns these into $\tilde O(n^{3/2+\varepsilon})$ and $\tilde O(n^{2-\varepsilon})$. At $\varepsilon=0$ the bounds are $n^{3/2}$ query time and $n^2$ space; at $\varepsilon=\frac12$ they are $n^2$ and $n^{3/2}$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.1 ('Set delta = 1/2 - eps and t = 2 eps. Then the query time is O~(n^{3/2+eps}) and the space is O~(n^{2-eps})'), p.14; Section 3 (delta in [0,1)), p.6; discussion after Theorem 1.1 (endpoints eps = 0 and eps = 1/2), p.2

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Sections 1 and 5.1, pp.2 and 14: for `ε ∈ [0, 1/2]` the choice `δ = 1/2 - ε`, `t = 2ε`
is admissible (`δ ∈ [0, 1)`, `t ∈ [0, 1]`); it makes the query exponents `2 - δ` and
`1 + δ + t` both equal `3/2 + ε` and the space exponent `2 - t/2` equal `2 - ε`; and the
exponents range over `[3/2, 2]`, from `(3/2, 2)` at `ε = 0` to `(2, 3/2)` at `ε = 1/2`. -/
theorem parameter_ranges (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    (0 ≤ 1 / 2 - ε ∧ 1 / 2 - ε < 1) ∧ (0 ≤ 2 * ε ∧ 2 * ε ≤ 1) ∧
      (2 - (1 / 2 - ε) = 3 / 2 + ε ∧ 1 + (1 / 2 - ε) + 2 * ε = 3 / 2 + ε ∧
        2 - 2 * ε / 2 = 2 - ε) ∧
      (3 / 2 ≤ 3 / 2 + ε ∧ 3 / 2 + ε ≤ 2 ∧ 3 / 2 ≤ 2 - ε ∧ 2 - ε ≤ 2) := by sorry

end RecoveryStorage3SUM.Tradeoff
