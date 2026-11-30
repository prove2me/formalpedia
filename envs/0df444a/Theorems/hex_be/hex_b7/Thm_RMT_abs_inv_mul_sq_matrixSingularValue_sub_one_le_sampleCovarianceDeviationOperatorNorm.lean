-- Prove2me | Theorems.hex_be.hex_b7.Thm_RMT_abs_inv_mul_sq_matrixSingularValue_sub_one_le_sampleCovarianceDeviationOperatorNorm
-- name    : RMT.abs_inv_mul_sq_matrixSingularValue_sub_one_le_sampleCovarianceDeviationOperatorNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:14.135387+00:00
-- url     : https://prove2.me/theorems/beb7e371-6e94-5c57-8357-193cb9a88c09
-- title:
--   RMT: abs inv mul sq matrix Singular Value sub one le sample Covariance Deviation Operator Norm
-- statement:
--   The RMT construction uses the abs inv mul sq matrix Singular Value sub one le sample Covariance Deviation Operator Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L239-L290
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L239-L290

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
omit [MeasurableSpace Ω]

theorem RMT.abs_inv_mul_sq_matrixSingularValue_sub_one_le_sampleCovarianceDeviationOperatorNorm
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hk : k < n) :
    |(m : ℝ)⁻¹ * matrixSingularValue A k ^ 2 - 1| ≤
      sampleCovarianceDeviationOperatorNorm A := by sorry
