-- Prove2me | Theorems.hex_b4.hex_97.Thm_RealIntervals_BoundedInterval_contains_Ioo
-- name    : RealIntervals.BoundedInterval_contains_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:24.095247+00:00
-- url     : https://prove2.me/theorems/b497bf7c-cf5a-5018-aa6a-c66851d91914
-- title:
--   Real Intervals: Bounded Interval contains Ioo
-- statement:
--   The Real Intervals construction uses the Bounded Interval contains Ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L274-L281
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L274-L281

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.BoundedInterval_contains_Ioo (I : BoundedInterval)
    : Ioo I.left_endpoint I.right_endpoint ⊆ BoundedInterval_as_set I := by sorry
