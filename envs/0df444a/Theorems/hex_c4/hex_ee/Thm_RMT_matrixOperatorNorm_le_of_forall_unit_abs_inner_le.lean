-- Prove2me | Theorems.hex_c4.hex_ee.Thm_RMT_matrixOperatorNorm_le_of_forall_unit_abs_inner_le
-- name    : RMT.matrixOperatorNorm_le_of_forall_unit_abs_inner_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:59.561053+00:00
-- url     : https://prove2.me/theorems/c4ee153c-e0d9-5777-bdda-10b29d5f8633
-- title:
--   RMT: matrix Operator Norm le of forall unit abs inner le
-- statement:
--   If all unit-vector bilinear forms of a rectangular matrix are bounded by `B`, then its
--   operator norm is bounded by `B`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L464-L472
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L464-L472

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

theorem RMT.matrixOperatorNorm_le_of_forall_unit_abs_inner_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), ∀ y : EuclideanSpace ℝ (Fin m),
      ‖x‖ = 1 → ‖y‖ = 1 → |inner ℝ (A.toEuclideanLin x) y| ≤ B) :
    matrixOperatorNorm A ≤ B := by sorry
