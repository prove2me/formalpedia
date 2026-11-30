-- Prove2me | Theorems.hex_be.hex_22.Thm_N4Code_odd_choose_le_middle_low
-- name    : N4Code.odd_choose_le_middle_low
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:54:51.23473+00:00
-- url     : https://prove2.me/theorems/be22b93d-a43e-45be-8c1e-87f1a93a3b6d
-- title:
--   N4 Code: odd choose le middle low
-- statement:
--   For odd |5|, C(|5|,r) ≤ C(|5|,(|5|−1)/2) (the middle binomial).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5568-L5574
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5568-L5574

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.odd_choose_le_middle_low {c5 r : ℕ} (hodd : Odd c5) :
    Nat.choose c5 r ≤ Nat.choose c5 ((c5 - 1) / 2) := by sorry
