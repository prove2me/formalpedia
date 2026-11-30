-- Prove2me | Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
-- name    : BN.IsTotallyNonneg.apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:44:42.916596+00:00
-- url     : https://prove2.me/theorems/ab8cb3ce-6917-5157-90c1-7badd5cb60b5
-- title:
--   Is Totally Nonneg: apply
-- statement:
--   Totally nonnegative matrices are entrywise nonnegative (the `k = 1`
--   minors).
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L53-L56
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L53-L56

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

theorem BN.IsTotallyNonneg.apply {A : Matrix m n ℝ} (hA : IsTotallyNonneg A)
    (i : m) (j : n) : 0 ≤ A i j := by sorry
