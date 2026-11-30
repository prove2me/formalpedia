-- Prove2me | Theorems.hex_b9.hex_8e.Thm_N4Code_lin_y_rel_5
-- name    : N4Code.lin_y_rel_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:45.262052+00:00
-- url     : https://prove2.me/theorems/b98ebf84-eccf-5044-9425-962d90d7a14e
-- title:
--   N4 Code: lin y rel 5
-- statement:
--   y ∈ Y5 → d_C(y) + 1 = d_{C'}(F_t y) = d_P.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1049-L1070
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L1049-L1070

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_y_rel_5 {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    {y : Word n} (hy : linY5 C t y) :
    dCode C y + 1 = dCode C' (flipBit t y) ∧ dCode C' (flipBit t y) = linP C y := by sorry
