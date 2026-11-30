-- Prove2me | Theorems.hex_6a.hex_f9.Thm_N4Code_lin_y_rel_1
-- name    : N4Code.lin_y_rel_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:37.721003+00:00
-- url     : https://prove2.me/theorems/6af9a1f3-d797-490c-a371-43194b7b3252
-- title:
--   N4 Code: lin y rel 1
-- statement:
--   y ∈ Y1 → d_C(y) = d_{C'}(y) = d_O.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L940-L963
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L940-L963

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_y_rel_1 {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    {y : Word n} (hy : linY1 C t y) :
    dCode C y = dCode C' y ∧ dCode C y = linO C y := by sorry
