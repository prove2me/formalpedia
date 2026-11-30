-- Prove2me | Theorems.hex_a8.hex_1a.Thm_RMT_fixed_unit_vector_matrix_apply_sq_sub_dim_tail_hdp
-- name    : RMT.fixed_unit_vector_matrix_apply_sq_sub_dim_tail_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:02.966327+00:00
-- url     : https://prove2.me/theorems/a81a917d-9bfb-5b10-bb16-5ae0d2e3faf0
-- title:
--   RMT: fixed unit vector matrix apply sq sub dim tail hdp
-- statement:
--   The RMT construction uses the fixed unit vector matrix apply sq sub dim tail hdp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3490-L3503
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3490-L3503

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

theorem RMT.fixed_unit_vector_matrix_apply_sq_sub_dim_tail_hdp {m n : ℕ}
    (hm : 0 < m) {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K u : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hK : 0 < K) (hu : 0 ≤ u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    (μ {ω | u ≤ |‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ)|}).toReal ≤
      2 * exp (-(1 / (4 * hdpHansonWrightConstant)) *
        min (u ^ 2 / (K ^ 4 * (m : ℝ))) (u / K ^ 2)) := by sorry
