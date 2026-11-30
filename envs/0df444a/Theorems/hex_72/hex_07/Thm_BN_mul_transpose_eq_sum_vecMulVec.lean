-- Prove2me | Theorems.hex_72.hex_07.Thm_BN_mul_transpose_eq_sum_vecMulVec
-- name    : BN.mul_transpose_eq_sum_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:19.431436+00:00
-- url     : https://prove2.me/theorems/720761e7-10b4-5bf4-abdb-a12d840d7511
-- title:
--   BN: mul transpose eq sum vec Mul Vec
-- statement:
--   The BN construction uses the mul transpose eq sum vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L61-L64
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L61-L64

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]

theorem BN.mul_transpose_eq_sum_vecMulVec {r : Type*} [Fintype r] (A : Matrix n r ℝ) :
    A * Aᵀ = ∑ a, vecMulVec (A.col a) (A.col a) := by sorry
