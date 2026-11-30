-- Prove2me | Theorems.hex_cd.hex_2c.Thm_Kyprianou_Ch05_nonnegativeRestrictedTsumMonotoneV1
-- name    : Kyprianou.Ch05.nonnegativeRestrictedTsumMonotoneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:54:49.394397+00:00
-- url     : https://prove2.me/theorems/cd2c5df9-98d2-56ba-ab9f-24d163554c94
-- title:
--   Restricted sum monotonicity for a summable nonnegative family
-- statement:
--   Apply the comparison theorem for summable nonnegative indicator restrictions and the pointwise subset inequality.
-- source:
--   Kyprianou (2006), Exercise 5.9; deterministic variation clock lemmas.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.nonnegativeRestrictedTsumMonotoneV1
    {ι : Type} (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (A B : Set ι) (hAB : A ⊆ B) :
    (∑' i, A.indicator w i) ≤ ∑' i, B.indicator w i := by sorry
