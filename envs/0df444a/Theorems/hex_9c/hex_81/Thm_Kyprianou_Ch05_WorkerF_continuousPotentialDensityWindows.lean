-- Prove2me | Theorems.hex_9c.hex_81.Thm_Kyprianou_Ch05_WorkerF_continuousPotentialDensityWindows
-- name    : Kyprianou.Ch05.WorkerF.continuousPotentialDensityWindows
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:31:00.565055+00:00
-- url     : https://prove2.me/theorems/9c8135ea-c011-452c-82a9-28e582a1543e
-- title:
--   continuousPotentialDensityWindows
-- statement:
--   Integrate the continuous potential density over a positive interval, and rewrite its mass as the difference of the two strict potential tails. The creeping density identity scales the integral by drift.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.continuousPotentialDensityWindows
    (V : Measure ℝ) [IsFiniteMeasure V] (p u : ℝ → ℝ) (d : ℝ)
    (hc : ContinuousOn u (Ioi 0))
    (hn : ∀ x, 0 < x → 0 ≤ u x)
    (hD : V.restrict (Ioi 0) =
      ((volume : Measure ℝ).restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (u x)))
    (hp : ∀ x, 0 < x → p x = d*u x) :
    ∀ x y : ℝ, 0 < x → x < y → IntegrableOn p (Ioo x y) ∧
      (∫ t in Ioo x y, p t) = d*((V (Ioi x)).toReal-(V (Ioi y)).toReal) := by
  sorry
