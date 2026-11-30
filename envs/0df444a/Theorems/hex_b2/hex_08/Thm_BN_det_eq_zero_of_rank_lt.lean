-- Prove2me | Theorems.hex_b2.hex_08.Thm_BN_det_eq_zero_of_rank_lt
-- name    : BN.det_eq_zero_of_rank_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:00.020521+00:00
-- url     : https://prove2.me/theorems/b20897f1-e8ac-44be-b24f-9113c2bbd36d
-- title:
--   BN: det eq zero of rank lt
-- statement:
--   The BN construction uses the det eq zero of rank lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L94-L100
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L94-L100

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

theorem BN.det_eq_zero_of_rank_lt {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (h : A.rank < r) : A.det = 0 := by sorry
