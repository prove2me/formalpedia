-- Prove2me | Theorems.hex_7b.hex_b2.Thm_Mata2024_Bridges_finiteDiscountCashToReal
-- name    : Mata2024.Bridges.finiteDiscountCashToReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:32:10.87095+00:00
-- url     : https://prove2.me/theorems/7bb2199e-e277-594c-8b99-28f035d71a65
-- title:
--   Finite Discount Cash To Real
-- statement:
--   Finite Discount Cash To Real. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.finiteDiscountCashToReal {A : Type} [MeasurableSpace A] (μ : Measure A)
    (w : A → ℝ) (hw : Measurable w) (h0 : ∀ a, 0 ≤ w a)
    (L R : A → ℝ≥0∞) (hL : Measurable L) (hR : Measurable R)
    (hl : (∫⁻ a, ENNReal.ofReal (w a)*L a ∂μ) < ⊤)
    (hr : (∫⁻ a, ENNReal.ofReal (w a)*R a ∂μ) < ⊤) (β : ℝ) :
    Integrable (fun a => w a*((L a).toReal-β*(R a).toReal)) μ ∧
    (∫⁻ a,ENNReal.ofReal (w a)*L a ∂μ).toReal-β*(∫⁻ a,ENNReal.ofReal (w a)*R a ∂μ).toReal =
      ∫ a,w a*((L a).toReal-β*(R a).toReal) ∂μ := by sorry
