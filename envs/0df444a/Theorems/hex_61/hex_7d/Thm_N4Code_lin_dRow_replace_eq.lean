-- Prove2me | Theorems.hex_61.hex_7d.Thm_N4Code_lin_dRow_replace_eq
-- name    : N4Code.lin_dRow_replace_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:05.806268+00:00
-- url     : https://prove2.me/theorems/617d8aa7-748b-4f58-b544-866db035feaa
-- title:
--   N4 Code: lin d Row replace eq
-- statement:
--   Replacing a type-3 column by type 5 leaves rows 1 and 4 unchanged.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L855-L864
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L855-L864

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_dRow_replace_eq {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col3) (j : Fin 4) (hj : j ≠ 1) (hj2 : j ≠ 2) :
    dRow (replaceColumn C t col5) j y = dRow C j y := by sorry
