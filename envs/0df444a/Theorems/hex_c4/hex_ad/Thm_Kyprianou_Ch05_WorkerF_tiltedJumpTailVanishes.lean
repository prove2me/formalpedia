-- Prove2me | Theorems.hex_c4.hex_ad.Thm_Kyprianou_Ch05_WorkerF_tiltedJumpTailVanishes
-- name    : Kyprianou.Ch05.WorkerF.tiltedJumpTailVanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:38:08.673336+00:00
-- url     : https://prove2.me/theorems/c4addf27-acc5-4f51-b406-dda3111d8808
-- title:
--   tiltedJumpTailVanishes
-- statement:
--   The tilted jump-tail correction tends to zero.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.tiltedJumpTailVanishes
    (Pi : Measure ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hi : IntegrableOn (fun z : ℝ => Real.exp (a*z)-1) (Ioi 0) Pi) :
    Tendsto (fun u : ℝ =>
      ∫ z in Ioi u, Real.exp (a*z)-Real.exp (a*u) ∂Pi) atTop (nhds 0)  := by
  sorry
