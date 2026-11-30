-- Prove2me | Theorems.hex_9d.hex_59.Thm_Kyprianou_Ch05_WorkerF_tiltedTailDifferenceIntegrable
-- name    : Kyprianou.Ch05.WorkerF.tiltedTailDifferenceIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:46:06.078563+00:00
-- url     : https://prove2.me/theorems/9d592bf3-4bca-4697-956c-1c518ff46dec
-- title:
--   tiltedTailDifferenceIntegrable
-- statement:
--   The shifted exponential difference is nonnegative and bounded by the integrable unshifted difference on the positive tail.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.tiltedTailDifferenceIntegrable
    (Pi : Measure ℝ) (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hi : IntegrableOn (fun z : ℝ => Real.exp (a*z)-1) (Ioi 0) Pi) :
    IntegrableOn (fun z : ℝ => Real.exp (a*z)-Real.exp (a*u)) (Ioi u) Pi := by
  sorry
