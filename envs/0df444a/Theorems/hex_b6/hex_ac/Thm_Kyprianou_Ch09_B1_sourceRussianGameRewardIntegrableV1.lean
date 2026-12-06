-- Prove2me | Theorems.hex_b6.hex_ac.Thm_Kyprianou_Ch09_B1_sourceRussianGameRewardIntegrableV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameRewardIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:24:09.034387+00:00
-- url     : https://prove2.me/theorems/b6acc6e6-ddc5-5b68-aa51-548d408365db
-- title:
--   Integrability of Russian-option stopped rewards
-- statement:
--   Dominate the actual stopped rewards by the proved original-measure envelope.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- The shared uniform BV envelope applies equally to admissible infinite stops. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameRewardIntegrableV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (q x : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hq : ψ 1 < q) (hq0 : 0 ≤ q) (hx : 0 ≤ x) :
    ∀ τ, AdmissibleStop F τ → Integrable (russianGain X q x τ) P := by sorry
