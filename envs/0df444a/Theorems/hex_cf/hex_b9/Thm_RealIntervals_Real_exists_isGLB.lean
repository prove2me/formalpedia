-- Prove2me | Theorems.hex_cf.hex_b9.Thm_RealIntervals_Real_exists_isGLB
-- name    : RealIntervals.Real.exists_isGLB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:32:23.980453+00:00
-- url     : https://prove2.me/theorems/cfb94ee4-c150-51b6-9c3a-4e059c2df5f8
-- title:
--   Real: exists is GLB
-- statement:
--   The Real construction uses the exists is GLB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L15-L20
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L15-L20

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.Real.exists_isGLB {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S)
    : ∃ x, IsGLB S x := by sorry
