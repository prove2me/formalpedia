-- Prove2me | Theorems.hex_b7.hex_3b.Thm_RealIntervals_isBoundedInterval_Ioo
-- name    : RealIntervals.isBoundedInterval_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:35:24.589867+00:00
-- url     : https://prove2.me/theorems/b73bfdcd-8940-46a4-8676-b9abf9259015
-- title:
--   Real Intervals: is Bounded Interval Ioo
-- statement:
--   The Real Intervals construction uses the is Bounded Interval Ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L201-L202
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L201-L202

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.isBoundedInterval_Ioo (a b : ℝ) (lt : a < b) : isBoundedInterval (Ioo a b) := by sorry
