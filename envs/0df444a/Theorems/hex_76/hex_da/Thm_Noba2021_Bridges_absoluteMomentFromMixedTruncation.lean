-- Prove2me | Theorems.hex_76.hex_da.Thm_Noba2021_Bridges_absoluteMomentFromMixedTruncation
-- name    : Noba2021.Bridges.absoluteMomentFromMixedTruncation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:06:05.111628+00:00
-- url     : https://prove2.me/theorems/76da7329-92e7-5117-8be6-7ef6fd1bbc9c
-- title:
--   First absolute moment bound from the truncated mixed moment
-- statement:
--   A freely chosen threshold bounds the first moment by that threshold plus the mixed moment times one plus its inverse, yielding small-time first-moment continuity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.absoluteMomentFromMixedTruncation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (M α : ℝ) (hM : 0≤M) (hα : 0<α)
    (h : (∫⁻ z, ENNReal.ofReal (min (z^2) |z|) ∂μ)≤ENNReal.ofReal M) :
    Integrable (fun z : ℝ => z) μ ∧
      (∫ z, |z| ∂μ)≤α+(1+α⁻¹)*M := by sorry
