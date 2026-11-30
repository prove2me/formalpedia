-- Prove2me | Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
-- name    : N4Code.linear_dRow0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:35.728382+00:00
-- url     : https://prove2.me/theorems/b4d1443e-2702-4ab8-9c18-4dc6b61c55ae
-- title:
--   N4 Code: linear d Row0
-- statement:
--   `d_{row 1}` of a linear code: `w3 + w5 + w6`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L342-L350
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L342-L350

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_dRow0 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y =
      w_i (linearCode n3 n5 n6) 3 y + w_i (linearCode n3 n5 n6) 5 y +
        w_i (linearCode n3 n5 n6) 6 y := by sorry
