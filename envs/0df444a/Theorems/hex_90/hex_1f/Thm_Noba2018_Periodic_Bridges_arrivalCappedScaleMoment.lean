-- Prove2me | Theorems.hex_90.hex_1f.Thm_Noba2018_Periodic_Bridges_arrivalCappedScaleMoment
-- name    : Noba2018.Periodic.Bridges.arrivalCappedScaleMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:22:32.214438+00:00
-- url     : https://prove2.me/theorems/901fc1db-7c2a-5736-b82b-283dae8cb8e7
-- title:
--   Exponential moment of the capped continuation scale
-- statement:
--   Split the exponential integral of the scale evaluated at the smaller of the barrier and current reserve into its below-barrier and constant tail terms.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.arrivalCappedScaleMoment (W : ℝ → ℝ) (θ b : ℝ) (hθ : 0 < θ) (hb : 0 ≤ b)
    (hf : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0)) :
    IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (min b y)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*W (min b y)) =
      (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*W y) -
      (∫ y in Ioi b, Real.exp (-θ*y)*W y) + W b * Real.exp (-θ*b)/θ := by sorry
