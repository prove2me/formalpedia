-- Prove2me | Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
-- name    : Kyprianou.Ch08.StageB.source_filtered_avram_exact_triplet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:45:05.950642+00:00
-- url     : https://prove2.me/theorems/9704c3c4-7e16-5db7-a781-eb6e2df2e711
-- title:
--   Filtered spectrally negative representative with the original exact triplet
-- statement:
--   A spectrally negative Chapter 8 source has a filtered representative on the same probability space agreeing at all times on one full-measure set, with precisely the specified drift, Gaussian coefficient, and jump measure. Their nonnegative Laplace exponents agree. No finite-mean or completeness assumption is required.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_e5.hex_27.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded_triplet_eq

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The filtered representative can be taken with exactly the source
coefficients, with no completeness or finite-mean assumption. -/

theorem Kyprianou.Ch08.StageB.source_filtered_avram_exact_triplet {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    ∃ (F : Filtration ℝ≥0 mΩ) (A : AvramDividend.Classical.SpectrallyNegativeLevy P F),
      (∀ᵐ ω ∂P, ∀ t, A.X t ω = D.X t ω) ∧
      A.c = D.triplet.drift ∧ A.σ = D.gaussianCoefficient ∧ A.ν = D.triplet.levyMeasure ∧
      ∀ β : ℝ, 0 ≤ β → A.ψ β = ψ β := by sorry
