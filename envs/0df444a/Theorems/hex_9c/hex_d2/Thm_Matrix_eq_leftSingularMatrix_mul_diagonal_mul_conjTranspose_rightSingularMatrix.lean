-- Prove2me | Theorems.hex_9c.hex_d2.Thm_Matrix_eq_leftSingularMatrix_mul_diagonal_mul_conjTranspose_rightSingularMatrix
-- name    : Matrix.eq_leftSingularMatrix_mul_diagonal_mul_conjTranspose_rightSingularMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:05.298835+00:00
-- url     : https://prove2.me/theorems/9cd20c35-db28-5193-812f-773ef42f87dc
-- title:
--   Matrix: eq left Singular Matrix mul diagonal mul conj Transpose right Singular Matrix
-- statement:
--   Rectangular matrix form of the SVD reconstruction:
--   `A = U * Σ * Vᴴ`, where the columns of `U` and `V` are the chosen left and right singular vectors
--   and `Σ` is diagonal with entries `s_i`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L419-L430
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L419-L430

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.eq_leftSingularMatrix_mul_diagonal_mul_conjTranspose_rightSingularMatrix
    (A : Matrix m n 𝕜) :
    A =
      A.leftSingularMatrix * A.singularValueDiagonalMatrix *
        A.rightSingularMatrixᴴ := by sorry
