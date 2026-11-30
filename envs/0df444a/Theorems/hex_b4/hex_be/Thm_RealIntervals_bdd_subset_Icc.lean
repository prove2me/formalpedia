-- Prove2me | Theorems.hex_b4.hex_be.Thm_RealIntervals_bdd_subset_Icc
-- name    : RealIntervals.bdd_subset_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:32:43.694235+00:00
-- url     : https://prove2.me/theorems/b4be5ba2-6f49-5f04-b327-27d8e2432bdd
-- title:
--   Real Intervals: bdd subset Icc
-- statement:
--   The Real Intervals construction uses the bdd subset Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L80-L85
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L80-L85

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.bdd_subset_Icc
    {X : Set ℝ} {infX supX : ℝ}
    (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    : X ⊆ Icc infX supX := by sorry
