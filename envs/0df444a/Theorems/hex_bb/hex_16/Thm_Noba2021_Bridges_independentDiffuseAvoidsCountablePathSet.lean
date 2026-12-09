-- Prove2me | Theorems.hex_bb.hex_16.Thm_Noba2021_Bridges_independentDiffuseAvoidsCountablePathSet
-- name    : Noba2021.Bridges.independentDiffuseAvoidsCountablePathSet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:17.030836+00:00
-- url     : https://prove2.me/theorems/bb16dfe9-f1c1-5cb5-af32-2c1b18715dce
-- title:
--   An independent diffuse time avoids a measurable countable set of path times
-- statement:
--   Apply product integration and the zero mass of each countable section.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.independentDiffuseAvoidsCountablePathSet {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ]
    (E : Set (Ω×ℝ)) (hE : MeasurableSet E)
    (hCount : ∀ᵐ ω ∂P, (Prod.mk ω ⁻¹' E).Countable) :
    (P.prod μ) E=0 := by sorry
