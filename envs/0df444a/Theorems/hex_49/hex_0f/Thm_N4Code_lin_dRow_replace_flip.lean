-- Prove2me | Theorems.hex_49.hex_0f.Thm_N4Code_lin_dRow_replace_flip
-- name    : N4Code.lin_dRow_replace_flip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:10.501418+00:00
-- url     : https://prove2.me/theorems/490f9e03-81ec-5a7d-b70d-3ceffa4220f5
-- title:
--   N4 Code: lin d Row replace flip
-- statement:
--   Replacing a type-3 column by type 5 flips rows 2 and 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L867-L880
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L867-L880

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_dRow_replace_flip {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col3) (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    dRow (replaceColumn C t col5) j y = dRow C j (flipBit t y) := by sorry
