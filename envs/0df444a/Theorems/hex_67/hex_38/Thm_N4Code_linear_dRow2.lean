-- Prove2me | Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
-- name    : N4Code.linear_dRow2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:29.279498+00:00
-- url     : https://prove2.me/theorems/6738151e-5a6d-5dfd-a675-faadc3da8ff7
-- title:
--   N4 Code: linear d Row2
-- statement:
--   `d_{row 3}` of a linear code: `(n3 − w3) + w5 + (n6 − w6)`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L367-L376
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L367-L376

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_dRow2 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y =
      (n3 - w_i (linearCode n3 n5 n6) 3 y) +
        w_i (linearCode n3 n5 n6) 5 y +
          (n6 - w_i (linearCode n3 n5 n6) 6 y) := by sorry
