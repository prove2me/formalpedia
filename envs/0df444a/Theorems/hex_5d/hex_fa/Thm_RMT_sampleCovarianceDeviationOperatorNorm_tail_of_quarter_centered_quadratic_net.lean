-- Prove2me | Theorems.hex_5d.hex_fa.Thm_RMT_sampleCovarianceDeviationOperatorNorm_tail_of_quarter_centered_quadratic_net
-- name    : RMT.sampleCovarianceDeviationOperatorNorm_tail_of_quarter_centered_quadratic_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:08.149382+00:00
-- url     : https://prove2.me/theorems/5dfa2ce4-ba46-5bea-9c13-c7901042aded
-- title:
--   RMT: sample Covariance Deviation Operator Norm tail of quarter centered quadratic net
-- statement:
--   The RMT construction uses the sample Covariance Deviation Operator Norm tail of quarter centered quadratic net property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3575-L3655
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3575-L3655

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

theorem RMT.sampleCovarianceDeviationOperatorNorm_tail_of_quarter_centered_quadratic_net
    {m n : ℕ} (hm : 0 < m)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (N : CenteredMatrixBilinearNet n n (1 / 4))
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K u : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hK : 0 < K) (hu : 0 < u) :
    (μ {ω | 2 * u < sampleCovarianceDeviationOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * (N.domainNet.card : ℝ) *
        exp (-(1 / (4 * hdpHansonWrightConstant)) *
          min (((m : ℝ) * u) ^ 2 / (K ^ 4 * (m : ℝ))) (((m : ℝ) * u) / K ^ 2)) := by sorry
