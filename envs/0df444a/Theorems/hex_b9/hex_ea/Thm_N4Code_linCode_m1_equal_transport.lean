-- Prove2me | Theorems.hex_b9.hex_ea.Thm_N4Code_linCode_m1_equal_transport
-- name    : N4Code.linCode_m1_equal_transport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:11.567714+00:00
-- url     : https://prove2.me/theorems/b9eab3e3-22b6-4f34-864d-3afc2279cc78
-- title:
--   N4 Code: lin Code m1 equal transport
-- statement:
--   Transport a role-swapped 3→5 comparison (roles (a,c,b)) to the
--   `linCode` form with `UniversalEqual` (used for the λ-equality of the two
--   ideals in the n = 3k and n = 3k+1 residues).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7693-L7728
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7693-L7728

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linCode_m1_equal_transport {n a b c : ℕ} (_ha : 1 ≤ a) (hsum : a + b + c = n)
    (hsum' : (a - 1) + b + (c + 1) = n)
    (h : UniversalEqual
      (cast (congrArg Code (by omega : (a - 1) + (c + 1) + b = a + c + b))
        (linearCode (a - 1) (c + 1) b))
      (linearCode a c b)) :
    UniversalEqual (linCode (a - 1) b (c + 1) hsum') (linCode a b c hsum) := by sorry
