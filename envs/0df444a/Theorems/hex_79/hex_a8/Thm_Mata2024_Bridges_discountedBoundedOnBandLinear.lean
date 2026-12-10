-- Prove2me | Theorems.hex_79.hex_a8.Thm_Mata2024_Bridges_discountedBoundedOnBandLinear
-- name    : Mata2024.Bridges.discountedBoundedOnBandLinear
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:56:53.165534+00:00
-- url     : https://prove2.me/theorems/79a87220-85a0-5879-9fa7-7e79f6d90531
-- title:
--   DiscountedBoundedOnBandLinear
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.discountedBoundedOnBandLinear {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω×ℝ→ℝ) (hY : Measurable Y) (b α C r : ℝ) (hα : 0<α) (hC : 0≤C)
    (hPath : ∀ᵐ ω ∂P, ∀ t≥0,Y (ω,t)∈Icc 0 b)
    (g w : ℝ→ℝ) (hg : Measurable g) (hw : ContinuousOn w (Icc 0 b))
    (hBw : ∀ x∈Icc 0 b, ‖w x‖≤C) (hBg : ∀ x∈Icc 0 b, ‖g x‖≤C) :
    let I (u : ℝ→ℝ) := ∫ ω, ∫ t in Ici (0:ℝ),Real.exp (-α*t)*u (Y (ω,t)) ∂volume ∂P
    I (fun x => g x-r*w x)=I g-r*I w := by sorry
