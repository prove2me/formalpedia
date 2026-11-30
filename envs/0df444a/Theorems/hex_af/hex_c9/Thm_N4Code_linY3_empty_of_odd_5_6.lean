-- Prove2me | Theorems.hex_af.hex_c9.Thm_N4Code_linY3_empty_of_odd_5_6
-- name    : N4Code.linY3_empty_of_odd_5_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:28.283865+00:00
-- url     : https://prove2.me/theorems/afc9ac3c-02a5-5d60-a49d-83eb0d00ae8b
-- title:
--   N4 Code: lin Y3 empty of odd 5 6
-- statement:
--   Odd n5 + n6 makes Y3 empty.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3373-L3382
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3373-L3382

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_empty_of_odd_5_6 {n3 n5 n6 : ℕ} (h : Odd (n5 + n6))
    (y : Word (n3 + n5 + n6)) (t : Fin (n3 + n5 + n6))
    (hcol : linearCode n3 n5 n6 t = col3) :
    ¬ linY3 (linearCode n3 n5 n6) t y := by sorry
