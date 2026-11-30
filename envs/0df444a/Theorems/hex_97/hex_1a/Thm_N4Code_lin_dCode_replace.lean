-- Prove2me | Theorems.hex_97.hex_1a.Thm_N4Code_lin_dCode_replace
-- name    : N4Code.lin_dCode_replace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:25.271803+00:00
-- url     : https://prove2.me/theorems/971a7ae2-e7f6-54d8-a084-458cc2acb29d
-- title:
--   N4 Code: lin d Code replace
-- statement:
--   d_{C'}(y) = min(d_O(y), d_P'(y)) for the 3 → 5 change (paper eq. dcp).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L883-L896
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L883-L896

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_dCode_replace {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col3) :
    dCode (replaceColumn C t col5) y = min (linO C y) (linPp C t y) := by sorry
