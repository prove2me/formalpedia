-- Prove2me | Theorems.hex_93.hex_7d.Thm_Matrix_norm_apply_rightSingularVectorBasis
-- name    : Matrix.norm_apply_rightSingularVectorBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:37.489961+00:00
-- url     : https://prove2.me/theorems/937d62c8-7b70-5cae-82d5-5651fd446f5c
-- title:
--   Matrix: norm apply right Singular Vector Basis
-- statement:
--   Applying `A` to a right singular vector has norm equal to the corresponding singular value.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L238-L257
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L238-L257

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.norm_apply_rightSingularVectorBasis
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    ‖A.toEuclideanLin (A.rightSingularVectorBasis i)‖ = A.singularValues i := by sorry
