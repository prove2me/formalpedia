-- Prove2me | Theorems.hex_7b.hex_d3.Thm_RealIntervals_connected_bddAbove_subset_contains_Ioo
-- name    : RealIntervals.connected_bddAbove_subset_contains_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:32:32.808744+00:00
-- url     : https://prove2.me/theorems/7bd3621b-7c2e-4f2a-b58b-5fe3174e095c
-- title:
--   Real Intervals: connected bdd Above subset contains Ioo
-- statement:
--   The Real Intervals construction uses the connected bdd Above subset contains Ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L28-L39
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L28-L39

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.connected_bddAbove_subset_contains_Ioo {X : Set ℝ} {supX : ℝ} {x : ℝ}
    (conn : IsConnected X) (h_supX : IsLUB X supX) (xX : x ∈ X)
    : Ioo x supX ⊆ X := by sorry
