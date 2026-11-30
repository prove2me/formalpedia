-- Prove2me | Theorems.hex_5c.hex_80.Thm_N4Code_linCode_swap13_equiv
-- name    : N4Code.linCode_swap13_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:40.198547+00:00
-- url     : https://prove2.me/theorems/5c807116-1284-48d6-a083-61e99836e2ce
-- title:
--   N4 Code: lin Code swap13 equiv
-- statement:
--   swap13 (3↔6) equivalence for `linCode`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7289-L7295
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7289-L7295

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linCode_swap13_equiv {n : ℕ} {a b c : ℕ} (h1 : a + b + c = n) (h2 : c + b + a = n) :
    Equivalent (linCode a b c h1) (linCode c b a h2) := by sorry
