-- Prove2me | Theorems.hex_c2.hex_11.Thm_Kyprianou_Ch05_WorkerF_tiltedComplementPointwise
-- name    : Kyprianou.Ch05.WorkerF.tiltedComplementPointwise
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:42:26.074813+00:00
-- url     : https://prove2.me/theorems/c211772c-10e0-4587-94aa-ae788fa48873
-- title:
--   tiltedComplementPointwise
-- statement:
--   Exponential tilting converts the complement factor into a difference of exponentials.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.tiltedComplementPointwise
    (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) :
    ENNReal.ofReal (Real.exp (a*z)) *
      ENNReal.ofReal (1-Real.exp (-(a+b)*z)) =
      ENNReal.ofReal (Real.exp (a*z)-Real.exp (-b*z))  := by
  sorry
