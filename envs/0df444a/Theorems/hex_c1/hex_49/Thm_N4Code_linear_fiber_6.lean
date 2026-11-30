-- Prove2me | Theorems.hex_c1.hex_49.Thm_N4Code_linear_fiber_6
-- name    : N4Code.linear_fiber_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:19.290407+00:00
-- url     : https://prove2.me/theorems/c149a554-eef7-40d4-93ff-2d6da83094bc
-- title:
--   N4 Code: linear fiber 6
-- statement:
--   The type-6 columns of `linearCode n3 n5 n6` are exactly the last `n6`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L109-L137
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L109-L137

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_fiber_6 {n3 n5 n6 : ℕ} :
    fiber (linearCode n3 n5 n6) 6 =
      (Finset.univ : Finset (Fin (n3 + n5 + n6))).filter
        (fun t => n3 + n5 ≤ t.val) := by sorry
