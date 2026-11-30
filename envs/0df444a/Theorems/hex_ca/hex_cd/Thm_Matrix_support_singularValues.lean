-- Prove2me | Theorems.hex_ca.hex_cd.Thm_Matrix_support_singularValues
-- name    : Matrix.support_singularValues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:35.579587+00:00
-- url     : https://prove2.me/theorems/cacd053c-47e9-5dd1-87d4-2542e779d328
-- title:
--   Matrix: support singular Values
-- statement:
--   The support of the singular-value sequence has cardinality equal to the rank.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L142-L144
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L142-L144

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.support_singularValues (A : Matrix m n 𝕜) :
    A.singularValues.support = Finset.range (finrank 𝕜 A.toEuclideanLin.range) := by sorry
