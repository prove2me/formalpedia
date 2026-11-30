-- Prove2me | Theorems.hex_7d.hex_e9.Thm_RealIntervals_characterize_Ioi
-- name    : RealIntervals.characterize_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:43.829247+00:00
-- url     : https://prove2.me/theorems/7de96184-909d-4052-96be-a59976bdf364
-- title:
--   Real Intervals: characterize Ioi
-- statement:
--   The Real Intervals construction uses the characterize Ioi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L368-L380
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L368-L380

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind

theorem RealIntervals.characterize_Ioi {X : Set ℝ} (conn : IsConnected X)
    {infX : ℝ} (h_infX : IsGLB X infX) (infX_X : infX ∉ X)
    (above : ¬ BddAbove X) : X = Ioi infX := by sorry
