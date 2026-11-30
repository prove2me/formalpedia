-- Prove2me | Theorems.hex_7d.hex_e7.Thm_N4Code_lin_y_rel_4
-- name    : N4Code.lin_y_rel_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:44.74369+00:00
-- url     : https://prove2.me/theorems/7de7d61c-d445-58ef-a635-93d5177280c4
-- title:
--   N4 Code: lin y rel 4
-- statement:
--   y ∈ Y4 → d_C(y) = d_O = d_{C'}(F_t y) = d_P.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1020-L1046
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1020-L1046

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_y_rel_4 {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    {y : Word n} (hy : linY4 C t y) :
    dCode C y = linO C y ∧ dCode C y = dCode C' (flipBit t y) ∧
      dCode C' (flipBit t y) = linP C y := by sorry
