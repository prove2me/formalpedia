-- Prove2me | Theorems.hex_d1.hex_ca.Thm_BN_IsTotallyNonneg_det_submatrix_monotone
-- name    : BN.IsTotallyNonneg.det_submatrix_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:03:59.770282+00:00
-- url     : https://prove2.me/theorems/d1ca8920-e1ae-4839-9533-2050f249b905
-- title:
--   Is Totally Nonneg: det submatrix monotone
-- statement:
--   If `A` is totally nonnegative and `I`, `J` are merely nondecreasing, the
--   corresponding minor is still nonnegative: a repeated index forces determinant
--   `0` when `k ≥ 2`, and an injective monotone map is strictly increasing.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L71-L79
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L71-L79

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

theorem BN.IsTotallyNonneg.det_submatrix_monotone {A : Matrix m n ℝ}
    (hA : IsTotallyNonneg A) {k : ℕ} {I : Fin k → m} {J : Fin k → n}
    (hI : Monotone I) (hJ : Monotone J) : 0 ≤ (A.submatrix I J).det := by sorry
