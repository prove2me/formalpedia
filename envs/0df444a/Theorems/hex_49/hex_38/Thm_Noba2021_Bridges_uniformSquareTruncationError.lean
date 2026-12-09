-- Prove2me | Theorems.hex_49.hex_38.Thm_Noba2021_Bridges_uniformSquareTruncationError
-- name    : Noba2021.Bridges.uniformSquareTruncationError
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:50.699051+00:00
-- url     : https://prove2.me/theorems/4938dfc7-eba1-5579-9ec9-be050687a751
-- title:
--   Uniform truncation error from a square-moment bound
-- statement:
--   The first moment beyond truncation is bounded by the second moment divided by the cutoff.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.uniformSquareTruncationError (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Measurable f) (hn : ∀ x, 0≤f x) (hi : Integrable f μ)
    (B : ℝ≥0∞) (hB : B<⊤)
    (h : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ)≤B)
    (M : ℝ) (hM : 0<M) :
    |(∫ x, f x ∂μ)-(∫ x, min (f x) M ∂μ)|≤B.toReal/M := by sorry
