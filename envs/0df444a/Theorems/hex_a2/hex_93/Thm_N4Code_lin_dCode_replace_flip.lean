-- Prove2me | Theorems.hex_a2.hex_93.Thm_N4Code_lin_dCode_replace_flip
-- name    : N4Code.lin_dCode_replace_flip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:28.541769+00:00
-- url     : https://prove2.me/theorems/a2932be8-070d-5d68-8067-0ee068d97ad6
-- title:
--   N4 Code: lin d Code replace flip
-- statement:
--   d_{C'}(F_t y) = min(d_O'(y), d_P(y)) for the 3 → 5 change (paper eq. dcpf).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L899-L904
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L899-L904

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_dCode_replace_flip {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col3) :
    dCode (replaceColumn C t col5) (flipBit t y) = min (linOp C t y) (linP C y) := by sorry
