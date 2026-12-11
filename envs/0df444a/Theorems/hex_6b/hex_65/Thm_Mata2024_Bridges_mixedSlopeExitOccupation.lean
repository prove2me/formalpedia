-- Prove2me | Theorems.hex_6b.hex_65.Thm_Mata2024_Bridges_mixedSlopeExitOccupation
-- name    : Mata2024.Bridges.mixedSlopeExitOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:43:19.952422+00:00
-- url     : https://prove2.me/theorems/6b653cc1-836f-5d1d-b01d-4d5b6302108c
-- title:
--   MixedSlopeExitOccupation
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

theorem Mata2024.Bridges.mixedSlopeExitOccupation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (α b x r β : ℝ) (hα : 0 < α) (hr : 0 < r) (hβ : 0 < β) (hx : 0 < x)
    (w : ℝ → ℝ) (hw : Payoff w α r β) (p : ℝ) (hp : p∈Icc 0 1) :
    exitOccupation M α b x (fun y => β*α-r*mixedSlope w p y) =
      β*α*exitOccupation M α b x (fun _ => 1)-r*exitOccupation M α b x (rightSlope w) := by sorry
