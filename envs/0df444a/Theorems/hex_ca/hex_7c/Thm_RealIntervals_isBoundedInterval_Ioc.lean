-- Prove2me | Theorems.hex_ca.hex_7c.Thm_RealIntervals_isBoundedInterval_Ioc
-- name    : RealIntervals.isBoundedInterval_Ioc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:35:28.217228+00:00
-- url     : https://prove2.me/theorems/ca7cb575-5cbf-4e0f-93a8-3cbad1ce1650
-- title:
--   Real Intervals: is Bounded Interval Ioc
-- statement:
--   The Real Intervals construction uses the is Bounded Interval Ioc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L203-L204
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L203-L204

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.isBoundedInterval_Ioc (a b : ℝ) (lt : a < b) : isBoundedInterval (Ioc a b) := by sorry
