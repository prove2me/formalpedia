-- Prove2me | Theorems.hex_6b.hex_48.Thm_N4Code_linY3_empty_n3_1
-- name    : N4Code.linY3_empty_n3_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:04.026904+00:00
-- url     : https://prove2.me/theorems/6b48d692-2143-48b9-91c5-e5dc33a98555
-- title:
--   N4 Code: lin Y3 empty n3 1
-- statement:
--   Y3 is empty when n3 = 1 (a type-3 column cannot witness the flip).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3089-L3115
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3089-L3115

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY3_empty_n3_1 {n3 n5 n6 : ℕ} (hn3 : n3 = 1)
    (y : Word (n3 + n5 + n6)) (t : Fin (n3 + n5 + n6))
    (hcol : linearCode n3 n5 n6 t = col3) :
    ¬ linY3 (linearCode n3 n5 n6) t y := by sorry
