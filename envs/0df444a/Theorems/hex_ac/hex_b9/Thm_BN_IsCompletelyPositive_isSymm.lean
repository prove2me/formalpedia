-- Prove2me | Theorems.hex_ac.hex_b9.Thm_BN_IsCompletelyPositive_isSymm
-- name    : BN.IsCompletelyPositive.isSymm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:31.497346+00:00
-- url     : https://prove2.me/theorems/acb9dce5-2922-416a-b140-ffed201fbc3d
-- title:
--   Is Completely Positive: is Symm
-- statement:
--   The Is Completely Positive construction uses the is Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L99-L101
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L99-L101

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

theorem BN.IsCompletelyPositive.isSymm {C : Matrix n n ℝ} (hC : IsCompletelyPositive C) :
    C.IsSymm := by sorry
