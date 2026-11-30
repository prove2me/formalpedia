-- Prove2me | Theorems.hex_bb.hex_bf.Thm_BN_det_mul_width3_two
-- name    : BN.det_mul_width3_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:10.899347+00:00
-- url     : https://prove2.me/theorems/bbbf26d2-8bdf-4a99-a1f4-ebfac76b202c
-- title:
--   BN: det mul width3 two
-- statement:
--   Direct expansion of a `2 × 2` determinant of a product through width `3`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L185-L194
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L185-L194

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]

theorem BN.det_mul_width3_two (P : Matrix (Fin 2) (Fin 3) ℝ)
    (Q : Matrix (Fin 3) (Fin 2) ℝ) :
    (P * Q).det =
      (P.submatrix id (Fin.succAbove 0)).det * (Q.submatrix (Fin.succAbove 0) id).det +
      (P.submatrix id (Fin.succAbove 1)).det * (Q.submatrix (Fin.succAbove 1) id).det +
      (P.submatrix id (Fin.succAbove 2)).det * (Q.submatrix (Fin.succAbove 2) id).det := by sorry
