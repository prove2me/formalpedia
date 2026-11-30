-- Prove2me | Theorems.hex_c4.hex_cc.Thm_RealIntervals_connected_bddBelow_subset_contains_Ioo
-- name    : RealIntervals.connected_bddBelow_subset_contains_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:33:01.193881+00:00
-- url     : https://prove2.me/theorems/c4ccdbce-0b71-487a-b0ab-e189ffc39e77
-- title:
--   Real Intervals: connected bdd Below subset contains Ioo
-- statement:
--   The Real Intervals construction uses the connected bdd Below subset contains Ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L41-L52
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L41-L52

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.connected_bddBelow_subset_contains_Ioo {X : Set ℝ} {infX : ℝ} {x : ℝ}
    (conn : IsConnected X) (h_infX : IsGLB X infX) (xX : x ∈ X)
    : Ioo infX x ⊆ X := by sorry
