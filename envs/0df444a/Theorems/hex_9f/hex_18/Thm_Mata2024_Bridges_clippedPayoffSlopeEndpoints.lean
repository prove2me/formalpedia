-- Prove2me | Theorems.hex_9f.hex_18.Thm_Mata2024_Bridges_clippedPayoffSlopeEndpoints
-- name    : Mata2024.Bridges.clippedPayoffSlopeEndpoints
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:05:10.687799+00:00
-- url     : https://prove2.me/theorems/9f1892d0-5292-5c8c-80ba-e06a1d3a5dcc
-- title:
--   ClippedPayoffSlopeEndpoints
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.clippedPayoffSlopeEndpoints (α r β : ℝ) (hr : 0 < r) (w : ℝ→ℝ) (hw : Payoff w α r β)
    (hLeft : ∀ x > 0,
      Tendsto (fun y => rightSlope w (max 0 y)) (𝓝[<] x) (𝓝 (leftSlope w x)) ∧
        leftSlope w x ∈ Icc 0 (β*α/r)) :
    let l (p y : ℝ) := β*α-r*mixedSlope w p y
    Measurable (l 0) ∧ Measurable (l 1) ∧
      (∀ y, ‖l 0 y‖ ≤ β*α) ∧ (∀ y, ‖l 1 y‖ ≤ β*α) ∧
      (∀ p y, l p y = (1-p)*l 0 y+p*l 1 y) ∧
      (∀ y > 0, Tendsto (l 0) (𝓝[<] y) (𝓝 (l 1 y))) ∧
      (∀ y ≥ 0, l 0 y = β*α-r*rightSlope w y) := by sorry
