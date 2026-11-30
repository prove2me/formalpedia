-- Prove2me | Theorems.hex_a2.hex_07.Thm_RealIntervals_interior_BoundedInterval
-- name    : RealIntervals.interior_BoundedInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:55.981941+00:00
-- url     : https://prove2.me/theorems/a2079251-27b6-455b-bdea-b8adaf615f76
-- title:
--   Real Intervals: interior Bounded Interval
-- statement:
--   The Real Intervals construction uses the interior Bounded Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L305-L313
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L305-L313

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.interior_BoundedInterval (I : BoundedInterval)
    : interior (BoundedInterval_as_set I) = Ioo I.left_endpoint I.right_endpoint := by sorry
