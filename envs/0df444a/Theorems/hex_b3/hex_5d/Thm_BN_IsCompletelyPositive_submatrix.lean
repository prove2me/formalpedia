-- Prove2me | Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
-- name    : BN.IsCompletelyPositive.submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:39:02.832325+00:00
-- url     : https://prove2.me/theorems/b35d02f0-7a9d-5032-af6d-d7a1ba25a861
-- title:
--   Is Completely Positive: submatrix
-- statement:
--   The Is Completely Positive construction uses the submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L111-L118
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L111-L118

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

theorem BN.IsCompletelyPositive.submatrix {ι : Type*} [Fintype ι] {C : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) (e : ι → n) :
    IsCompletelyPositive (C.submatrix e e) := by sorry
