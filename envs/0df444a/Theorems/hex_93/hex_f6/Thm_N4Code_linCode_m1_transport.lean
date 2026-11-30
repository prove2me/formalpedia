-- Prove2me | Theorems.hex_93.hex_f6.Thm_N4Code_linCode_m1_transport
-- name    : N4Code.linCode_m1_transport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:18.550966+00:00
-- url     : https://prove2.me/theorems/93f6c1b4-05c2-5b1a-8e9c-d6707ba56868
-- title:
--   N4 Code: lin Code m1 transport
-- statement:
--   Transport a role-swapped 3→5 comparison (roles (a,c,b)) to
--   `C(a−1,b,c+1) > C(a,b,c)`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7299-L7333
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7299-L7333

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linCode_m1_transport {n a b c : ℕ} (_ha : 1 ≤ a) (hsum : a + b + c = n)
    (hsum' : (a - 1) + b + (c + 1) = n)
    (h : UniversalStrictBetter
      (cast (congrArg Code (by omega : (a - 1) + (c + 1) + b = a + c + b))
        (linearCode (a - 1) (c + 1) b))
      (linearCode a c b)) :
    UniversalStrictBetter (linCode (a - 1) b (c + 1) hsum') (linCode a b c hsum) := by sorry
