-- Prove2me | Theorems.hex_ca.hex_b6.Thm_Matrix_singularValues_pos_iff_lt_finrank_range
-- name    : Matrix.singularValues_pos_iff_lt_finrank_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:23.507148+00:00
-- url     : https://prove2.me/theorems/cab61406-6d90-58ca-927c-325a66208e70
-- title:
--   Matrix: singular Values pos iff lt finrank range
-- statement:
--   A singular value is positive exactly before the rank of the associated linear map.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L147-L149
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L147-L149

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.singularValues_pos_iff_lt_finrank_range (A : Matrix m n 𝕜) {i : ℕ} :
    0 < A.singularValues i ↔ i < finrank 𝕜 A.toEuclideanLin.range := by sorry
