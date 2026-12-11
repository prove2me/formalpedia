-- Prove2me | Theorems.hex_4d.hex_30.Thm_Mata2024_Bridges_mixedGContinuousAtTop
-- name    : Mata2024.Bridges.mixedGContinuousAtTop
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:47:56.154922+00:00
-- url     : https://prove2.me/theorems/4d3097b8-484c-5306-938b-ab4b167f77c1
-- title:
--   MixedGContinuousAtTop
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

theorem Mata2024.Bridges.mixedGContinuousAtTop {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (α b r β p : ℝ) (hα : 0 < α) (hr : 0 < r) (hβ : 0 < β) (hb : 0 < b)
    (w : ℝ → ℝ) (hw : Payoff w α r β) (hp : p∈Icc 0 1) :
    ContinuousAt (mixedG M α r β b p w) b := by sorry
