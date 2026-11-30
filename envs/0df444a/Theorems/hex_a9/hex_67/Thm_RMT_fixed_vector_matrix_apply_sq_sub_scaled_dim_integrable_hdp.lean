-- Prove2me | Theorems.hex_a9.hex_67.Thm_RMT_fixed_vector_matrix_apply_sq_sub_scaled_dim_integrable_hdp
-- name    : RMT.fixed_vector_matrix_apply_sq_sub_scaled_dim_integrable_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:01.233158+00:00
-- url     : https://prove2.me/theorems/a967ed32-017c-5d5f-9ddb-5d880a9cf17e
-- title:
--   RMT: fixed vector matrix apply sq sub scaled dim integrable hdp
-- statement:
--   The RMT construction uses the fixed vector matrix apply sq sub scaled dim integrable hdp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3387-L3454
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3387-L3454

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

theorem RMT.fixed_vector_matrix_apply_sq_sub_scaled_dim_integrable_hdp {m n : ℕ}
    (hm : 0 < m) {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    {x : EuclideanSpace ℝ (Fin n)} :
    Integrable
      (fun ω => (m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2) μ := by sorry
