-- Prove2me | Theorems.hex_56.hex_c6.Thm_Mata2024_Bridges_upperInteriorKillLeftLimit
-- name    : Mata2024.Bridges.upperInteriorKillLeftLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:49:47.382014+00:00
-- url     : https://prove2.me/theorems/56c6ac3f-5e6e-57db-a446-c0c20e2d346e
-- title:
--   UpperInteriorKillLeftLimit
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.upperInteriorKillLeftLimit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b : ℝ) (hb : 0 < b) (x : ℕ→ℝ) (hx : ∀ n, x n∈Ioo 0 b) (hL : Tendsto x atTop (𝓝 b)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => (strictBelow (upper M b (x n)) 0 ω : ℝ≥0∞)) atTop
        (𝓝 (strictBelow (upper M b b) 0 ω : ℝ≥0∞)) ∧
      Tendsto (fun n => (weakBelow (upper M b (x n)) 0 ω : ℝ≥0∞)) atTop
        (𝓝 (weakBelow (upper M b b) 0 ω : ℝ≥0∞)) ∧
      (∀ n, strictBelow (upper M b (x n)) 0 ω ≤ strictBelow (upper M b b) 0 ω) ∧
      (∀ n, weakBelow (upper M b (x n)) 0 ω ≤ weakBelow (upper M b b) 0 ω) := by sorry
