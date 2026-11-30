-- Prove2me | Theorems.hex_af.hex_f5.Thm_RealIntervals_pair_has_other
-- name    : RealIntervals.pair_has_other
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:31.586261+00:00
-- url     : https://prove2.me/theorems/aff510d8-3e03-4f2e-b275-ba0f7aed5421
-- title:
--   Real Intervals: pair has other
-- statement:
--   The Real Intervals construction uses the pair has other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L336-L342
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L336-L342

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.pair_has_other {a b c : ℝ} (ne : a ≠ b) (h : c ∈ ({a, b} : Set ℝ))
    : ∃ (d : ℝ), d ∈ ({a, b} : Set ℝ) ∧ d ≠ c  := by sorry
