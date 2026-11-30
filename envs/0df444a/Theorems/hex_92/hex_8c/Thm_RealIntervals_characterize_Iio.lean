-- Prove2me | Theorems.hex_92.hex_8c.Thm_RealIntervals_characterize_Iio
-- name    : RealIntervals.characterize_Iio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:51.776614+00:00
-- url     : https://prove2.me/theorems/928cb855-37d5-5fb5-97c7-94c2fdd28411
-- title:
--   Real Intervals: characterize Iio
-- statement:
--   The Real Intervals construction uses the characterize Iio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L403-L415
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L403-L415

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.characterize_Iio {X : Set ℝ} (conn : IsConnected X)
    {supX : ℝ} (h_supX : IsLUB X supX) (supX_X : supX ∉ X)
    (below : ¬ BddBelow X) : X = Iio supX := by sorry
