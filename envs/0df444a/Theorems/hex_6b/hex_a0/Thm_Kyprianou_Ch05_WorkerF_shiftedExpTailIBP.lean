-- Prove2me | Theorems.hex_6b.hex_a0.Thm_Kyprianou_Ch05_WorkerF_shiftedExpTailIBP
-- name    : Kyprianou.Ch05.WorkerF.shiftedExpTailIBP
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:08:46.189142+00:00
-- url     : https://prove2.me/theorems/6ba0b036-fa66-51f6-b5e7-459399b9ae8c
-- title:
--   shiftedExpTailIBP
-- statement:
--   Subtract the complement integral from the constant integral using bounded exponential integrability.
-- source:
--   Kyprianou (2006), Exercise 5.8, strict-tail integration and limits

import Mathlib
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.shiftedExpTailIBP
    (μ : Measure ℝ) [IsFiniteMeasure μ] (x beta : ℝ) (hb : 0 < beta) :
    (∫ z in Ioi x, Real.exp (-beta*(z-x)) ∂μ) =
      (μ (Ioi x)).toReal - ∫ y in Ioi (0 : ℝ),
        beta * Real.exp (-beta*y) * (μ (Ioi (x+y))).toReal := by
  sorry
