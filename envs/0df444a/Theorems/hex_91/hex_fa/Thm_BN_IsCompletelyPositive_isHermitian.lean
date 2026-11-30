-- Prove2me | Theorems.hex_91.hex_fa.Thm_BN_IsCompletelyPositive_isHermitian
-- name    : BN.IsCompletelyPositive.isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:03:19.87757+00:00
-- url     : https://prove2.me/theorems/91fab95e-95e0-53a3-9e18-68d8fcfd15da
-- title:
--   Is Completely Positive: is Hermitian
-- statement:
--   The Is Completely Positive construction uses the is Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L94-L96
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L94-L96

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n]

theorem BN.IsCompletelyPositive.isHermitian {C : Matrix n n ℝ} (hC : IsCompletelyPositive C) :
    C.IsHermitian := by sorry
