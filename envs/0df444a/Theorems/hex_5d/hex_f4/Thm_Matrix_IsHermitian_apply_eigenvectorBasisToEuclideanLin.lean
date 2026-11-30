-- Prove2me | Theorems.hex_5d.hex_f4.Thm_Matrix_IsHermitian_apply_eigenvectorBasisToEuclideanLin
-- name    : Matrix.IsHermitian.apply_eigenvectorBasisToEuclideanLin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:57.060861+00:00
-- url     : https://prove2.me/theorems/5df41d86-63b6-5c9f-9e14-968b7f945197
-- title:
--   Is Hermitian: apply eigenvector Basis To Euclidean Lin
-- statement:
--   A Hermitian matrix acts diagonally on its Euclidean eigenbasis.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L614-L618
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L614-L618

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
open Matrix.IsHermitian
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)

theorem Matrix.IsHermitian.apply_eigenvectorBasisToEuclideanLin (i : Fin (Fintype.card n)) :
    A.toEuclideanLin (hA.eigenvectorBasisToEuclideanLin i) =
      (hA.eigenvaluesToEuclideanLin i : 𝕜) • hA.eigenvectorBasisToEuclideanLin i := by sorry
