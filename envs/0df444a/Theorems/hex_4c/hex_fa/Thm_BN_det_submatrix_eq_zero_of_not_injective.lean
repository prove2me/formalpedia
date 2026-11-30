-- Prove2me | Theorems.hex_4c.hex_fa.Thm_BN_det_submatrix_eq_zero_of_not_injective
-- name    : BN.det_submatrix_eq_zero_of_not_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:42.793278+00:00
-- url     : https://prove2.me/theorems/4cfae111-e3cc-5e6c-a252-02614278a4c2
-- title:
--   BN: det submatrix eq zero of not injective
-- statement:
--   The BN construction uses the det submatrix eq zero of not injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L59-L66
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L59-L66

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
omit [LinearOrder m] [LinearOrder n]

theorem BN.det_submatrix_eq_zero_of_not_injective {k : ℕ}
    (A : Matrix m n ℝ) {I : Fin k → m} {J : Fin k → n}
    (h : ¬ Injective I ∨ ¬ Injective J) : (A.submatrix I J).det = 0 := by sorry
