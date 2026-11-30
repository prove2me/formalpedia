-- Prove2me | Theorems.hex_4a.hex_e0.Thm_RealIntervals_ordconn_of_connected
-- name    : RealIntervals.ordconn_of_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:58.894295+00:00
-- url     : https://prove2.me/theorems/4ae05145-199b-4bb3-b29a-6c0a0be94e43
-- title:
--   Real Intervals: ordconn of connected
-- statement:
--   The Real Intervals construction uses the ordconn of connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L8-L12
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L8-L12

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.ordconn_of_connected {X : Set ℝ} (conn : IsConnected X)
    (a : ℝ) (aX : a ∈ X) (b : ℝ) (bX : b ∈ X) : Icc a b ⊆ X := by sorry
