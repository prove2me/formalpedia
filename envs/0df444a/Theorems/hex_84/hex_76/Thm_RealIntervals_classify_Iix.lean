-- Prove2me | Theorems.hex_84.hex_76.Thm_RealIntervals_classify_Iix
-- name    : RealIntervals.classify_Iix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:59.230178+00:00
-- url     : https://prove2.me/theorems/8476a5a3-156d-5d8e-b641-5fe1bf2e7f0b
-- title:
--   Real Intervals: classify Iix
-- statement:
--   The Real Intervals construction uses the classify Iix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L429-L436
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L429-L436

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.classify_Iix {X : Set ℝ} (conn : IsConnected X)
    (below : ¬ BddBelow X) (above : BddAbove X)
    : ∃ a : ℝ, (X = Iio a ∨ X = Iic a) := by sorry
