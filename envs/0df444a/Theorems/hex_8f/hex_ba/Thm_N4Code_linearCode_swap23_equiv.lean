-- Prove2me | Theorems.hex_8f.hex_ba.Thm_N4Code_linearCode_swap23_equiv
-- name    : N4Code.linearCode_swap23_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:59.495747+00:00
-- url     : https://prove2.me/theorems/8fbad8af-24fe-51c2-b505-d2cfc002289b
-- title:
--   N4 Code: linear Code swap23 equiv
-- statement:
--   The block permutation swapping the type-5 and type-6 regions of a
--   `linearCode`; with the row swap it makes `C(a,c,b)` equivalent to `C(a,b,c)`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6131-L6257
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6131-L6257

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linearCode_swap23_equiv (a b c : ℕ) :
    let n := a + b + c
    Equivalent (cast (congrArg Code (by omega : a + c + b = n)) (linearCode a c b))
      (cast (congrArg Code (by omega : a + b + c = n)) (linearCode a b c)) := by sorry
