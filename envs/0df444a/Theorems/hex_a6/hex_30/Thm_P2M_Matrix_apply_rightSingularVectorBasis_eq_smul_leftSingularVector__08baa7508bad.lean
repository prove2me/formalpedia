-- Prove2me | Theorems.hex_a6.hex_30.Thm_P2M_Matrix_apply_rightSingularVectorBasis_eq_smul_leftSingularVector__08baa7508bad
-- name    : P2M_Matrix_apply_rightSingularVectorBasis_eq_smul_leftSingularVector__08baa7508bad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:36.516379+00:00
-- url     : https://prove2.me/theorems/a6309ce0-45a9-581a-9e54-8f83847463fa
-- title:
--   P2 M Matrix apply right Singular Vector Basis eq smul left Singular Vector  08baa7508bad: P2 M Matrix apply right Singular Vector Basis eq smul left Singular Vector  08baa7508bad
-- statement:
--   The SVD proof relation `A v_i = s_i u_i`, with the zero singular-value case included by the
--   kernel lemma above.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L227-L235
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L227-L235

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem P2M_Matrix_apply_rightSingularVectorBasis_eq_smul_leftSingularVector__08baa7508bad
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    A.toEuclideanLin (A.rightSingularVectorBasis i) =
      ((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i := by sorry

alias «Matrix».«apply_rightSingularVectorBasis_eq_smul_leftSingularVector'» := P2M_Matrix_apply_rightSingularVectorBasis_eq_smul_leftSingularVector__08baa7508bad
