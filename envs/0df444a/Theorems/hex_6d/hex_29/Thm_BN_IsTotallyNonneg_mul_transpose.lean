-- Prove2me | Theorems.hex_6d.hex_29.Thm_BN_IsTotallyNonneg_mul_transpose
-- name    : BN.IsTotallyNonneg.mul_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:34.776141+00:00
-- url     : https://prove2.me/theorems/6d29b36f-7b42-505e-a7f9-d3843b72e137
-- title:
--   Is Totally Nonneg: mul transpose
-- statement:
--   The product `X * Yᵀ` of two three-column totally nonnegative matrices is
--   totally nonnegative. Size `r > 3` minors vanish by rank; smaller minors are
--   nonnegative sums of products of TN minors via Cauchy–Binet.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L264-L273
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L264-L273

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

theorem BN.IsTotallyNonneg.mul_transpose [LinearOrder ι] [LinearOrder κ]
    {X : Matrix ι (Fin 3) ℝ} {Y : Matrix κ (Fin 3) ℝ}
    (hX : IsTotallyNonneg X) (hY : IsTotallyNonneg Y) :
    IsTotallyNonneg (X * Yᵀ) := by sorry
