-- Prove2me | Theorems.hex_8c.hex_c1.Thm_Mata2024_Bridges_weightedTailCashLower
-- name    : Mata2024.Bridges.weightedTailCashLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:11.851671+00:00
-- url     : https://prove2.me/theorems/8cc1a417-5bb4-53ff-be3d-e63610645a3d
-- title:
--   Weighted Tail Cash Lower
-- statement:
--   Weighted Tail Cash Lower. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.weightedTailCashLower {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (w : A → ℝ) (hw : Measurable w) (h0 : ∀ a, 0 ≤ w a) (h1 : ∀ a, w a ≤ 1)
    (L R : A → ℝ≥0∞) (hL : Measurable L) (hR : Measurable R)
    (hl : (∫⁻ a, ENNReal.ofReal (w a)*L a ∂μ) < ⊤)
    (hr : (∫⁻ a, ENNReal.ofReal (w a)*R a ∂μ) < ⊤) (β : ℝ)
    (v : A → ℝ) (hv : Integrable (fun a => w a*v a) μ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ᵐ a ∂μ, v a-ε ≤ (L a).toReal-β*(R a).toReal) :
    (∫ a,w a*v a ∂μ)-ε*(μ univ).toReal ≤
      (∫⁻ a,ENNReal.ofReal (w a)*L a ∂μ).toReal-β*(∫⁻ a,ENNReal.ofReal (w a)*R a ∂μ).toReal := by sorry
