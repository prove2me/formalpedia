-- Prove2me | Theorems.hex_b4.hex_36.Thm_Kyprianou_Ch09_sourceZeroDiscountWhFromSurvivalV1
-- name    : Kyprianou.Ch09.sourceZeroDiscountWhFromSurvivalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:30:04.140038+00:00
-- url     : https://prove2.me/theorems/b43670b0-2390-583a-8d22-aeaf97abaa7a
-- title:
--   Perpetual infimum transform from the survival scale
-- statement:
--   Integrate the actual survival-scale law and identify the zero-discount coefficient using Chapter 8 one-sided passage.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Tactic.Ring


open MeasureTheory Set Filter
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1
open scoped NNReal ENNReal Topology

/-- A nonnegative real random variable's Laplace moment at one, written as
the weighted integral of its cumulative distribution function. -/

theorem Kyprianou.Ch09.sourceZeroDiscountWhFromSurvivalV1 {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (ψ : ℝ → ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν) (hDomain : McKeanDomain P ν X 0 e)
    (D : SpectrallyNegativeModel Ω P) (hDX : D.X = X)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W) (hW1 : 0 < W 0 1)
    (hPhi0 : Phi ψ 0 = 0) (hψ1 : 0 < ψ 1) :
    killedInfimumMoment P ν X e * ψ 1 = esscherDownCoefficient ψ 0 0 := by sorry
