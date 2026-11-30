-- Prove2me | Theorems.hex_c9.hex_c1.Thm_Kyprianou_Ch05_nonnegativePrefixGapLengthV1
-- name    : Kyprianou.Ch05.nonnegativePrefixGapLengthV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:54:59.481784+00:00
-- url     : https://prove2.me/theorems/c9c19642-0664-557e-a464-1458d15b420c
-- title:
--   Length of a strict-to-closed prefix jump gap
-- statement:
--   Subtract the strict prefix sum from the closed prefix sum. All summands except the one at i cancel, giving precisely w i.
-- source:
--   Kyprianou (2006), Exercise 5.9; deterministic variation clock lemmas.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.nonnegativePrefixGapLengthV1
    {ι : Type} [LinearOrder ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (i : ι) :
    (∑' j, (Iic i).indicator w j) -
      (∑' j, (Iio i).indicator w j) = w i := by sorry
