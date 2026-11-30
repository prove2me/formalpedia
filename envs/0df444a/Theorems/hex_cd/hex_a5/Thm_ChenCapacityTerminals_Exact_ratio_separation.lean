-- Prove2me | Theorems.hex_cd.hex_a5.Thm_ChenCapacityTerminals_Exact_ratio_separation
-- name    : ChenCapacityTerminals.Exact.ratio_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:30:44.587055+00:00
-- url     : https://prove2.me/theorems/cda557dc-4882-406f-8461-aa7cd1708e9c
-- title:
--   Distinct ratios with denominators $\le n-1$ are $1/(n-1)^2$ apart
-- statement:
--   Let $n$ be a natural number, let $a,c$ be integers and let $b,d$ be integers with $1\le b\le n-1$ and $1\le d\le n-1$. If $a/b\ne c/d$, then
--
--   $$
--   \left|\frac ab-\frac cd\right|\ \ge\ \frac1{(n-1)^2}.
--   $$
--
--   This separation step is used in the proof of Corollary 5.1, which computes weighted arboricity. The fractional arboricity $\Gamma_f=\max_U c(E[U])/(|U|-1)$ is a ratio whose denominator is at most $n-1$. So any two distinct candidate values are at least $1/(n-1)^2$ apart. As a result, a bisection interval of width below $n^{-3}$ contains at most one candidate. Likewise, a threshold test at $\Gamma_f-1/(2n^2)$ returns a set attaining $\Gamma_f$.
--
--   **Formalization Note** The ratios are real quotients of an integer numerator by a natural-number denominator, and $n-1$ is computed in $\mathbb R$. The hypotheses $1\le b\le n-1$ use truncated natural subtraction, which forces $n\ge2$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1: 'any two distinct such ratios differ by at least 1/(n-1)^2'.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact

theorem ratio_separation (n : ℕ) (a c : ℤ) (b d : ℕ) (hb : 1 ≤ b) (hbn : b ≤ n - 1)
    (hd : 1 ≤ d) (hdn : d ≤ n - 1) (hne : (a : ℝ) / b ≠ (c : ℝ) / d) :
    1 / ((n : ℝ) - 1) ^ 2 ≤ |(a : ℝ) / b - (c : ℝ) / d| := by sorry

end ChenCapacityTerminals.Exact
