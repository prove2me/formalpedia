-- Prove2me | Theorems.hex_65.hex_67.Thm_Kyprianou_Ch05_WorkerF_kernelDifferenceSplit
-- name    : Kyprianou.Ch05.WorkerF.kernelDifferenceSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:42:25.080354+00:00
-- url     : https://prove2.me/theorems/656794ec-310b-4322-8f1f-99d5807e5880
-- title:
--   kernelDifferenceSplit
-- statement:
--   The positive difference of the tilted and discounted exponentials splits into two nonnegative increments.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.kernelDifferenceSplit
    (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) :
    ENNReal.ofReal (Real.exp (a*z)-Real.exp (-b*z)) =
      ENNReal.ofReal (Real.exp (a*z)-1) +
        ENNReal.ofReal (1-Real.exp (-b*z))  := by
  sorry
