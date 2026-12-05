-- Prove2me | Theorems.hex_6c.hex_95.Thm_Kyprianou_Ch08_StageB_source_laplace_exponent_real_analytic
-- name    : Kyprianou.Ch08.StageB.source_laplace_exponent_real_analytic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:51:29.997924+00:00
-- url     : https://prove2.me/theorems/6c95be20-643e-53bb-9b52-a9e155a7b42d
-- title:
--   Source Laplace exponent analytic at positive arguments
-- statement:
--   The actual Chapter 8 source Laplace exponent is real analytic on the open positive halfline.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Probability.Moments.MGFAnalytic

set_option autoImplicit false
open Set Filter Topology ProbabilityTheory MeasureTheory Kyprianou.Ch08
open scoped NNReal ENNReal

/-- A positive argument lies inside the source moment domain; the source
    Laplace exponent is the time-one cumulant-generating function there. -/

theorem Kyprianou.Ch08.StageB.source_laplace_exponent_real_analytic (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    AnalyticOnNhd ℝ ψ (Ioi 0) := by sorry
