-- Prove2me | Theorems.hex_57.hex_33.Thm_Kyprianou_Ch05_discountSupOneIffInfZeroV1
-- name    : Kyprianou.Ch05.discountSupOneIffInfZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:45:53.161613+00:00
-- url     : https://prove2.me/theorems/5733c3f3-e3c7-4a27-8ea0-5d8a7bf32d41
-- title:
--   The supremum of exponential discounts is one exactly when the infimum of the extended nonnegative clocks is zero.
-- statement:
--   The supremum of exponential discounts is one exactly when the infimum of the extended nonnegative clocks is zero.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
open Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountSupOneIffInfZeroV1 (T : ℕ → ℝ≥0∞) :
    (⨆ n, if T n = ⊤ then 0 else ENNReal.ofReal (Real.exp (-(T n).toReal))) = 1 ↔
      (⨅ n, T n) = 0 := by sorry
