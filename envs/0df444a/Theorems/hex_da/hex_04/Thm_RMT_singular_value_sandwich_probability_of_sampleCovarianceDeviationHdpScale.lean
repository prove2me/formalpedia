-- Prove2me | Theorems.hex_da.hex_04.Thm_RMT_singular_value_sandwich_probability_of_sampleCovarianceDeviationHdpScale
-- name    : RMT.singular_value_sandwich_probability_of_sampleCovarianceDeviationHdpScale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:20.127153+00:00
-- url     : https://prove2.me/theorems/da04d3cd-875f-589f-bbfc-463d49687758
-- title:
--   RMT: singular value sandwich probability of sample Covariance Deviation Hdp Scale
-- statement:
--   The RMT construction uses the singular value sandwich probability of sample Covariance Deviation Hdp Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4175-L4216
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4175-L4216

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

theorem RMT.singular_value_sandwich_probability_of_sampleCovarianceDeviationHdpScale
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K B t : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hK : 0 < K) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hscale :
      2 * sampleCovarianceDeviationHdpScale m n K t ≤
        max (B / √(m : ℝ)) ((B / √(m : ℝ)) ^ 2)) :
    (μ {ω |
      √(m : ℝ) - B ≤ matrixSmallestSingularValue (randomMatrix A ω) ∧
        matrixSmallestSingularValue (randomMatrix A ω) ≤
          matrixLargestSingularValue (randomMatrix A ω) ∧
        matrixLargestSingularValue (randomMatrix A ω) ≤ √(m : ℝ) + B}).toReal ≥
      1 - 2 * exp (-(t ^ 2)) := by sorry
