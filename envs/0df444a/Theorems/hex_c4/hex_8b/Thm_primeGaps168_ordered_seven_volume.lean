-- Prove2me | Theorems.hex_c4.hex_8b.Thm_primeGaps168_ordered_seven_volume
-- name    : primeGaps168_ordered_seven_volume
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:21:50.037085+00:00
-- url     : https://prove2.me/theorems/c48bc664-d209-5dc0-b60e-860c16670110
-- title:
--   Volume bound for seven ordered factors in rows 12 through 15 of PrimeGaps168
-- statement:
--   Let $a\ge3/7$. For $x\in\mathbb R^6$ set $x_6=1-\sum_{i=0}^5 x_i$. Suppose every point of $D\subseteq\mathbb R^6$ satisfies
--   $$x_0\le x_1\le\cdots\le x_6,\qquad x_4+x_5+x_6\le a.$$
--   Prove that the Lebesgue outer measure of $D$ satisfies
--   $$\operatorname{vol}_6(D)\le\frac{(7a-3)^6}{435456\cdot 720}.$$
--   This controls the ordered region contributing to the seven-factor sieve integrals for rows 12 through 15.
-- source:
--   Derived for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k=12 through 15, j=5, N=7). See also https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditSymmetry.lean#L236-L255.

import Mathlib
open MeasureTheory Finset

theorem primeGaps168_ordered_seven_volume (a : ℝ) (hr : 0 ≤ 7*a-3) (D : Set (Fin 6 → ℝ))
    (h : ∀ x ∈ D, x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4 ∧
      x 4 ≤ x 5 ∧ x 5 ≤ 1 - ∑ i, x i ∧ x 4 + x 5 + (1 - ∑ i, x i) ≤ a) :
    volume D ≤ ENNReal.ofReal ((7*a-3)^6 / (435456*720)) := by sorry
