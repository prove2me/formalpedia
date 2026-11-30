-- Prove2me | Theorems.hex_72.hex_4b.Thm_N4Code_Y5HighCond_c3one_inner_le
-- name    : N4Code.Y5HighCond_c3one_inner_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:07.6705+00:00
-- url     : https://prove2.me/theorems/724bcc46-1089-5bbb-b0df-95fc6a29cc37
-- title:
--   N4 Code: Y5 High Cond c3one inner le
-- statement:
--   For fixed (w1, w6), the high Y5 w5-sum is bounded by the eq:of2-region
--   indicator times C(|5|,(|5|+1)/2).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5646-L5697
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5646-L5697

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5HighCond_c3one_inner_le {n : ℕ} (C : Code n) (w1 w6 : ℕ)
    (hw1le : w1 ≤ count C 1) (hw6le : w6 ≤ count C 6)
    (hodd5 : Odd (count C 5)) :
    (∑ w5 ∈ Finset.Icc 0 (count C 5),
        if Y5HighCondC3one C w1 w5 w6 then Nat.choose (count C 5) w5 else 0) ≤
      if count C 6 + 1 ≤ 2 * w6 ∧ 2 * (count C 1 - w1 + 1) + 2 * w6 ≤ count C 1 + count C 6 then
        Nat.choose (count C 5) ((count C 5 + 1) / 2)
      else 0 := by sorry
