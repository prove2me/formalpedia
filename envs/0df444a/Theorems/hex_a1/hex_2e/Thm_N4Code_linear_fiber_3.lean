-- Prove2me | Theorems.hex_a1.hex_2e.Thm_N4Code_linear_fiber_3
-- name    : N4Code.linear_fiber_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:13.182139+00:00
-- url     : https://prove2.me/theorems/a12ec1b5-29bd-5ccd-8ea0-3766bf66b1a6
-- title:
--   N4 Code: linear fiber 3
-- statement:
--   The type-3 columns of `linearCode n3 n5 n6` are exactly the first `n3`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L57-L79
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L57-L79

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_fiber_3 {n3 n5 n6 : ℕ} :
    fiber (linearCode n3 n5 n6) 3 =
      (Finset.univ : Finset (Fin (n3 + n5 + n6))).filter (fun t => t.val < n3) := by sorry
