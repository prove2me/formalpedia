-- Prove2me | Theorems.hex_cd.hex_32.Thm_N4Code_count_linCode_3
-- name    : N4Code.count_linCode_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:30.302485+00:00
-- url     : https://prove2.me/theorems/cd32cf88-e8e9-5fb6-959b-f8bc8e944a39
-- title:
--   N4 Code: count lin Code 3
-- statement:
--   `linCode` count of type 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8228-L8231
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8228-L8231

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.count_linCode_3 {n a b c : ℕ} (hsum : a + b + c = n) :
    count (linCode a b c hsum) 3 = a := by sorry
