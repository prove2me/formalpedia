-- Prove2me | Theorems.hex_9d.hex_3f.Thm_RealIntervals_x_lt_excluded_supX
-- name    : RealIntervals.x_lt_excluded_supX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:51.550349+00:00
-- url     : https://prove2.me/theorems/9d3fc1e4-9f13-46d2-b13f-bb9e152e744e
-- title:
--   Real Intervals: x lt excluded sup X
-- statement:
--   The Real Intervals construction uses the x lt excluded sup X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L87-L93
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L87-L93

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.x_lt_excluded_supX {x supX : ℝ} (xX: x ∈ X)
    (h_supX: IsLUB X supX) (supX_X : supX ∉ X) : x < supX := by sorry
