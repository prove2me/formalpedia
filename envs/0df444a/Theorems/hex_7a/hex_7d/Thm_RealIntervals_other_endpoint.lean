-- Prove2me | Theorems.hex_7a.hex_7d.Thm_RealIntervals_other_endpoint
-- name    : RealIntervals.other_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:36:23.337237+00:00
-- url     : https://prove2.me/theorems/7a7d4b6b-ac19-58fa-abf6-19820299a77c
-- title:
--   Real Intervals: other endpoint
-- statement:
--   The Real Intervals construction uses the other endpoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L344-L353
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L344-L353

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.other_endpoint
    {X : Set ℝ} (int : (interior X) ≠ ∅)
    (conn : IsConnected X) (above : BddAbove X) (below : BddBelow X)
    (a : ℝ) (ha: a ∈ frontier X) : ∃b : ℝ, b ∈ frontier X ∧ b ≠ a:= by sorry
