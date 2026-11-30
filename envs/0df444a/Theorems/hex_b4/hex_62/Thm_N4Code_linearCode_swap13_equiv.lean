-- Prove2me | Theorems.hex_b4.hex_62.Thm_N4Code_linearCode_swap13_equiv
-- name    : N4Code.linearCode_swap13_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:49.233454+00:00
-- url     : https://prove2.me/theorems/b4623a5f-a281-5ed8-ad9d-fdee134ea23b
-- title:
--   N4 Code: linear Code swap13 equiv
-- statement:
--   The block permutation swapping the type-3 and type-6 regions of a
--   `linearCode`; with the row swap it makes `C(c,b,a)` equivalent to `C(a,b,c)`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6281-L6436
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6281-L6436

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linearCode_swap13_equiv (a b c : ℕ) :
    let n := a + b + c
    Equivalent (cast (congrArg Code (by omega : c + b + a = n)) (linearCode c b a))
      (cast (congrArg Code (by omega : a + b + c = n)) (linearCode a b c)) := by sorry
