-- Prove2me | Theorems.hex_88.hex_d3.Thm_RMT_sampleCovarianceDeviationOperatorNorm_expectation_hdp_bound_of_pos
-- name    : RMT.sampleCovarianceDeviationOperatorNorm_expectation_hdp_bound_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:33.984922+00:00
-- url     : https://prove2.me/theorems/88d3373d-3499-5b0c-afc6-7894db5e2564
-- title:
--   RMT: sample Covariance Deviation Operator Norm expectation hdp bound of pos
-- statement:
--   The RMT construction uses the sample Covariance Deviation Operator Norm expectation hdp bound of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4744-L5030
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4744-L5030

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]

theorem RMT.sampleCovarianceDeviationOperatorNorm_expectation_hdp_bound_of_pos
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ) (hK : 0 < K) :
    ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ ≤
      152 * hdpHansonWrightConstant * K ^ 2 *
        (√((n : ℝ) / (m : ℝ)) + (n : ℝ) / (m : ℝ)) := by sorry
