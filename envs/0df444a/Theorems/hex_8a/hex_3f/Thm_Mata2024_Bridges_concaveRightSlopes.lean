-- Prove2me | Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
-- name    : Mata2024.Bridges.concaveRightSlopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:49:03.462656+00:00
-- url     : https://prove2.me/theorems/8a3f64a0-79ec-5010-8f0e-67ddbff94dbd
-- title:
--   Right-slope bounds and asymptotic slopes for a concave payoff
-- statement:
--   The right slope of a concave payoff on the positive half-line is bounded by the chord bounds, brackets every chord and converges to its infimum at infinity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.concaveRightSlopes (f : ℝ → ℝ) (β : ℝ)
    (hc : ConcaveOn ℝ (Ici 0) f)
    (hb : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ f y-f x ∧ f y-f x ≤ β*(y-x)) :
    (∀ x ≥ 0, Tendsto (fun h => (f (x+h)-f x)/h) (𝓝[>] (0:ℝ)) (𝓝 (rightSlope f x))) ∧
    (∀ x ≥ 0, rightSlope f x ∈ Icc 0 β) ∧
    (∀ x ≥ 0, ∀ y > x, rightSlope f y ≤ (f y-f x)/(y-x) ∧ (f y-f x)/(y-x) ≤ rightSlope f x) ∧
    ∃ l ∈ Icc (0:ℝ) β, Tendsto (rightSlope f) atTop (𝓝 l) ∧
      ∀ x ≥ 0, l ≤ rightSlope f x := by sorry
