-- Prove2me | Theorems.hex_d0.hex_c0.Thm_RealIntervals_frontier_BoundedInterval
-- name    : RealIntervals.frontier_BoundedInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:32:22.157848+00:00
-- url     : https://prove2.me/theorems/d0c0dab4-0e0e-4039-84a2-280466962a7d
-- title:
--   Real Intervals: frontier Bounded Interval
-- statement:
--   The Real Intervals construction uses the frontier Bounded Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L331-L334
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L331-L334

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.frontier_BoundedInterval (I : BoundedInterval)
    : frontier (BoundedInterval_as_set I) = {I.left_endpoint, I.right_endpoint} := by sorry
