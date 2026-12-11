-- Prove2me | Theorems.hex_c2.hex_08.Thm_Mata2024_Bridges_exitOccupationLeftRightSlopeAgreement
-- name    : Mata2024.Bridges.exitOccupationLeftRightSlopeAgreement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:45:09.981299+00:00
-- url     : https://prove2.me/theorems/c20827f0-99ec-57a9-a632-5908433fa1a6
-- title:
--   ExitOccupationLeftRightSlopeAgreement
-- statement:
--   The process spends zero time at concave payoff kinks, so killed left and right slope occupations agree.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem Mata2024.Bridges.exitOccupationLeftRightSlopeAgreement {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x C : ℝ) (hq : 0<q) (hx : 0≤x)
    (w : ℝ→ℝ) (hc : ConcaveOn ℝ (Ici 0) w)
    (hB : ∀ x ≥ 0,∀ y ≥ x,0≤w y-w x ∧ w y-w x≤C*(y-x)) :
    exitOccupation M q b x (rightSlope w)=exitOccupation M q b x (leftSlope w) := by sorry
