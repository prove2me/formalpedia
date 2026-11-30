-- Prove2me | Theorems.hex_a4.hex_15.Thm_RMT_upperTriangleQuadraticCoeff_sq_le_four_mul
-- name    : RMT.upperTriangleQuadraticCoeff_sq_le_four_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:53.411874+00:00
-- url     : https://prove2.me/theorems/a41511a4-61a4-579c-aabb-4ba43cd3a025
-- title:
--   RMT: upper Triangle Quadratic Coeff sq le four mul
-- statement:
--   The RMT construction uses the upper Triangle Quadratic Coeff sq le four mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1950-L1958
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1950-L1958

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

theorem RMT.upperTriangleQuadraticCoeff_sq_le_four_mul {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (p : UpperTriangleIndex n) :
    upperTriangleQuadraticCoeff x p ^ 2 ≤ 4 * (x p.val.2 * x p.val.1) ^ 2 := by sorry
