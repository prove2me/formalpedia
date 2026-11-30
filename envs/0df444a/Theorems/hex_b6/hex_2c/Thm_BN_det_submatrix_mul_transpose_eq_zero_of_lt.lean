-- Prove2me | Theorems.hex_b6.hex_2c.Thm_BN_det_submatrix_mul_transpose_eq_zero_of_lt
-- name    : BN.det_submatrix_mul_transpose_eq_zero_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:09.966902+00:00
-- url     : https://prove2.me/theorems/b62c8ec7-7a1b-58e4-85d9-f1aace984e12
-- title:
--   BN: det submatrix mul transpose eq zero of lt
-- statement:
--   Square minors of size greater than `3` of a product `X * Yᵀ` vanish,
--   since the factors have only three columns (rank at most `3`).
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L236-L241
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L236-L241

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
variable {ι κ : Type*}

theorem BN.det_submatrix_mul_transpose_eq_zero_of_lt {r : ℕ} (hr : 3 < r)
    (X : Matrix ι (Fin 3) ℝ) (Y : Matrix κ (Fin 3) ℝ)
    (I : Fin r → ι) (J : Fin r → κ) :
    ((X * Yᵀ).submatrix I J).det = 0 := by sorry
