-- Prove2me | Theorems.hex_87.hex_42.Thm_primeGaps168_ordered_nine_volume
-- name    : primeGaps168_ordered_nine_volume
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:49:42.127769+00:00
-- url     : https://prove2.me/theorems/87421159-80f7-5970-a671-6307cadbc94a
-- title:
--   Volume of the ordered nine-factor region in row 17 of PrimeGaps168
-- statement:
--   Let $a\ge4/9$. For $x\in\mathbb R^8$ write $x_8=1-\sum_{i=0}^7 x_i$. Assume every point of $D\subseteq\mathbb R^8$ satisfies
--   $$x_0\le x_1\le\cdots\le x_8,\qquad x_5+x_6+x_7+x_8\le a.$$
--   Prove the Lebesgue outer measure bound
--   $$\operatorname{vol}_8(D)\le\frac{(9a-4)^8}{829440000\cdot 8!}.$$
--   The choice $a=0.44858$ controls the ordered region in the nine-factor sieve integral of row 17.
-- source:
--   Derived for Xinrui Li, PrimeGaps168, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k=17, j=7, N=9). See also https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditSymmetry.lean#L236-L255.

import Mathlib
open MeasureTheory Finset

theorem primeGaps168_ordered_nine_volume (a : ℝ) (hr : 0 ≤ 9*a-4) (D : Set (Fin 8 → ℝ))
    (h : ∀ x ∈ D, x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4 ∧ x 4 ≤ x 5 ∧ x 5 ≤ x 6 ∧ x 6 ≤ x 7 ∧ x 7 ≤ 1 - ∑ i, x i ∧ x 5 + x 6 + x 7 + (1 - ∑ i, x i) ≤ a) :
    volume D ≤ ENNReal.ofReal ((9*a-4)^8 / (829440000*40320)) := by sorry
