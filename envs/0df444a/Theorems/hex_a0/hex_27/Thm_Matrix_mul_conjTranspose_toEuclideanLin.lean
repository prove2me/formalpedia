-- Prove2me | Theorems.hex_a0.hex_27.Thm_Matrix_mul_conjTranspose_toEuclideanLin
-- name    : Matrix.mul_conjTranspose_toEuclideanLin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:52.0561+00:00
-- url     : https://prove2.me/theorems/a027bca7-9bcd-5a15-ad8f-9523b527fbc4
-- title:
--   Matrix: mul conj Transpose to Euclidean Lin
-- statement:
--   The Euclidean linear map associated to `A * Aᴴ` is `A ∘ A†`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L494-L500
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L494-L500

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.mul_conjTranspose_toEuclideanLin [DecidableEq m] (A : Matrix m n 𝕜) :
    (A * Aᴴ).toEuclideanLin = A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin := by sorry
