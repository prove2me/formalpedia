-- Prove2me | Theorems.hex_77.hex_d8.Thm_RealIntervals_connected_bdd_subset_contains_Ioo
-- name    : RealIntervals.connected_bdd_subset_contains_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:51.950801+00:00
-- url     : https://prove2.me/theorems/77d86b69-d68a-50f5-b5ad-3f56ca339bbc
-- title:
--   Real Intervals: connected bdd subset contains Ioo
-- statement:
--   The Real Intervals construction uses the connected bdd subset contains Ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L54-L78
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L54-L78

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.connected_bdd_subset_contains_Ioo
    {X : Set ℝ} {infX supX : ℝ}
    (conn : IsConnected X) (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    : Ioo infX supX ⊆ X := by sorry
