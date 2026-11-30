-- Prove2me | Theorems.hex_6b.hex_44.Thm_BN_IsCompletelyPositive_nonneg
-- name    : BN.IsCompletelyPositive.nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:00:22.66854+00:00
-- url     : https://prove2.me/theorems/6b44e543-8083-5c46-8507-e130e9a9637d
-- title:
--   Is Completely Positive: nonneg
-- statement:
--   The Is Completely Positive construction uses the nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L104-L108
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L104-L108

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

theorem BN.IsCompletelyPositive.nonneg {C : Matrix n n ℝ} (hC : IsCompletelyPositive C)
    (i j : n) : 0 ≤ C i j := by sorry
