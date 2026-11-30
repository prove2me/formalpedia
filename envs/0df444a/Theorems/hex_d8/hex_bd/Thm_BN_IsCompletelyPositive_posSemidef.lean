-- Prove2me | Theorems.hex_d8.hex_bd.Thm_BN_IsCompletelyPositive_posSemidef
-- name    : BN.IsCompletelyPositive.posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:27:25.037406+00:00
-- url     : https://prove2.me/theorems/d8bd74d3-4dc8-5c49-a2be-1dabe2539fdb
-- title:
--   Is Completely Positive: pos Semidef
-- statement:
--   The Is Completely Positive construction uses the pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L88-L91
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L88-L91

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

theorem BN.IsCompletelyPositive.posSemidef {C : Matrix n n ℝ} (hC : IsCompletelyPositive C) :
    C.PosSemidef := by sorry
