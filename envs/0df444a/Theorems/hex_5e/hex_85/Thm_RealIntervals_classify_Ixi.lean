-- Prove2me | Theorems.hex_5e.hex_85.Thm_RealIntervals_classify_Ixi
-- name    : RealIntervals.classify_Ixi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:44.906448+00:00
-- url     : https://prove2.me/theorems/5e858cbd-ee62-5c56-9002-ff675009d5ed
-- title:
--   Real Intervals: classify Ixi
-- statement:
--   The Real Intervals construction uses the classify Ixi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L394-L401
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L394-L401

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.classify_Ixi {X : Set ℝ} (conn : IsConnected X)
    (below : BddBelow X) (above : ¬ BddAbove X)
    : ∃ a : ℝ, (X = Ioi a ∨ X = Ici a) := by sorry
