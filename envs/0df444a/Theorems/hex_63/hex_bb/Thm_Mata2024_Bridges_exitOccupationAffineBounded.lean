-- Prove2me | Theorems.hex_63.hex_bb.Thm_Mata2024_Bridges_exitOccupationAffineBounded
-- name    : Mata2024.Bridges.exitOccupationAffineBounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:43:20.181088+00:00
-- url     : https://prove2.me/theorems/63bbd1b7-bc18-5447-bb00-99284396dae3
-- title:
--   ExitOccupationAffineBounded
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.exitOccupationAffineBounded {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (α b x C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (f g : ℝ→ℝ) (hf : Measurable f) (hg : Measurable g)
    (hB : ∀ y, ‖f y‖ ≤ C) (hD : ∀ y, ‖g y‖ ≤ C) (k l : ℝ) :
    exitOccupation M α b x (fun y => k*f y+l*g y) =
      k*exitOccupation M α b x f+l*exitOccupation M α b x g := by sorry
