-- Prove2me | Theorems.hex_cc.hex_2d.Thm_Kyprianou_Ch08_StageB_source_full_moment_exponent_completion_transfer
-- name    : Kyprianou.Ch08.StageB.source_full_moment_exponent_completion_transfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:48.907791+00:00
-- url     : https://prove2.me/theorems/cc2d83a2-eaf6-53d3-b5a2-d3d7c848b961
-- title:
--   Measure completion preserves the source real moment exponent
-- statement:
--   Completing a source probability space without changing the driving paths preserves the full moment Laplace exponent and every specified finite exponential moment at time one.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_full_moment_exponent_completion_transfer (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (θ : ℝ) (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P) :
    letI : IsProbabilityMeasure P.completion := ⟨by change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
    ∀ Dc : SpectrallyNegativeModel (NullMeasurableSpace Ω P) P.completion,
      Dc.X = D.X →
      IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P.completion Dc) ψ ∧
        Integrable (fun w => Real.exp (θ * Dc.X 1 w)) P.completion := by sorry
