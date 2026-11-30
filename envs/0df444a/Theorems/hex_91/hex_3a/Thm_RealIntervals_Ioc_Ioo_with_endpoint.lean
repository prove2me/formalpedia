-- Prove2me | Theorems.hex_91.hex_3a.Thm_RealIntervals_Ioc_Ioo_with_endpoint
-- name    : RealIntervals.Ioc_Ioo_with_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:33:17.83487+00:00
-- url     : https://prove2.me/theorems/913aa76d-8724-54fc-af86-ee47e2c7dd4c
-- title:
--   Real Intervals: Ioc Ioo with endpoint
-- statement:
--   The Real Intervals construction uses the Ioc Ioo with endpoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L114-L124
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L114-L124

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.Ioc_Ioo_with_endpoint {a b : ℝ} (hab : a < b)
    : Ioc a b = (Ioo a b) ∪ {b} := by sorry
