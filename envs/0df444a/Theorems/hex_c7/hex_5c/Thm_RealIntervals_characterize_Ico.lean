-- Prove2me | Theorems.hex_c7.hex_5c.Thm_RealIntervals_characterize_Ico
-- name    : RealIntervals.characterize_Ico
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:33:43.019144+00:00
-- url     : https://prove2.me/theorems/c75cb9bb-caa5-5806-9f1f-4449c7937da9
-- title:
--   Real Intervals: characterize Ico
-- statement:
--   The Real Intervals construction uses the characterize Ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L149-L160
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L149-L160

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.characterize_Ico {X : Set ℝ} (conn : IsConnected X) {infX supX : ℝ}
    (inf_lt_sup : infX < supX)
    (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    (infX_X : infX ∈ X) (supX_X : supX ∉ X)
    : X = Ico infX supX := by sorry
