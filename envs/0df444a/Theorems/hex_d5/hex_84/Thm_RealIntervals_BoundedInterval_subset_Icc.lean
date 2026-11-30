-- Prove2me | Theorems.hex_d5.hex_84.Thm_RealIntervals_BoundedInterval_subset_Icc
-- name    : RealIntervals.BoundedInterval_subset_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:32:12.55322+00:00
-- url     : https://prove2.me/theorems/d5842194-7e9b-5f0c-88fd-4f9f99c255ec
-- title:
--   Real Intervals: Bounded Interval subset Icc
-- statement:
--   The Real Intervals construction uses the Bounded Interval subset Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L265-L272
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L265-L272

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.BoundedInterval_subset_Icc (I : BoundedInterval)
    : BoundedInterval_as_set I ⊆ Icc I.left_endpoint I.right_endpoint := by sorry
