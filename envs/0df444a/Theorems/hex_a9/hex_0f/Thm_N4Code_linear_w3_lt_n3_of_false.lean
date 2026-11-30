-- Prove2me | Theorems.hex_a9.hex_0f.Thm_N4Code_linear_w3_lt_n3_of_false
-- name    : N4Code.linear_w3_lt_n3_of_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:18.338602+00:00
-- url     : https://prove2.me/theorems/a90f1e9e-6c03-5a4b-a46d-6e9fdc531e9c
-- title:
--   N4 Code: linear w3 lt n3 of false
-- statement:
--   `w3 < n3` when `y t = false` at a type-3 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1258-L1286
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1258-L1286

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_w3_lt_n3_of_false {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = false) :
    w_i (linearCode n3 n5 n6) 3 y < n3 := by sorry
