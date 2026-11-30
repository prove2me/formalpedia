-- Prove2me | Theorems.hex_c3.hex_f2.Thm_N4Code_lin_y_rel_2
-- name    : N4Code.lin_y_rel_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:38.585075+00:00
-- url     : https://prove2.me/theorems/c3f273e3-19ef-44bc-b559-86102db8a6eb
-- title:
--   N4 Code: lin y rel 2
-- statement:
--   y ∈ Y2 → d_C(y) = d_{C'}(F_t y) = d_P.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L966-L992
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L966-L992

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_y_rel_2 {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    {y : Word n} (hy : linY2 C t y) :
    dCode C y = dCode C' (flipBit t y) ∧ dCode C y = linP C y := by sorry
