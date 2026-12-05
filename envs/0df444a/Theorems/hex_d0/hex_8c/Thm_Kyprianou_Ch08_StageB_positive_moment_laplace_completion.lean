-- Prove2me | Theorems.hex_d0.hex_8c.Thm_Kyprianou_Ch08_StageB_positive_moment_laplace_completion
-- name    : Kyprianou.Ch08.StageB.positive_moment_laplace_completion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:53:00.892889+00:00
-- url     : https://prove2.me/theorems/d08c18a6-961e-5b3b-8ee2-f3f03086d84b
-- title:
--   Source Laplace exponent under probability completion
-- statement:
--   The ordinary nonnegative Laplace exponent for the actual process is not altered by completing its sample space.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.positive_moment_laplace_completion (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    letI : IsProbabilityMeasure P.completion := ⟨by change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
    ∀ Dc : SpectrallyNegativeModel (NullMeasurableSpace Ω P) P.completion,
      Dc.X = D.X →
      IsLaplaceExponent (SpectrallyNegativeModel.toData P.completion Dc) ψ := by sorry
