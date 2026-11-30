-- Prove2me | Theorems.hex_70.hex_be.Thm_RMT_abs_inner_toEuclideanLin_le_matrixOperatorNorm_mul_norm_sq
-- name    : RMT.abs_inner_toEuclideanLin_le_matrixOperatorNorm_mul_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:12.895521+00:00
-- url     : https://prove2.me/theorems/70be4265-b451-5481-a9c8-1a59e0d094e5
-- title:
--   RMT: abs inner to Euclidean Lin le matrix Operator Norm mul norm sq
-- statement:
--   The RMT construction uses the abs inner to Euclidean Lin le matrix Operator Norm mul norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L225-L236
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L225-L236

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

theorem RMT.abs_inner_toEuclideanLin_le_matrixOperatorNorm_mul_norm_sq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |inner ℝ (A.toEuclideanLin x) x| ≤ matrixOperatorNorm A * ‖x‖ ^ 2 := by sorry
