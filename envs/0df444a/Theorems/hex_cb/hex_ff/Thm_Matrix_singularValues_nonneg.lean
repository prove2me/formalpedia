-- Prove2me | Theorems.hex_cb.hex_ff.Thm_Matrix_singularValues_nonneg
-- name    : Matrix.singularValues_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:33.035722+00:00
-- url     : https://prove2.me/theorems/cbff8776-0445-54b7-9e61-2b88630db5dc
-- title:
--   Matrix: singular Values nonneg
-- statement:
--   Singular values are nonnegative.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L87-L88
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L87-L88

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.singularValues_nonneg (A : Matrix m n 𝕜) (i : ℕ) : 0 ≤ A.singularValues i := by sorry
