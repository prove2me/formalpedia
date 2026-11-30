-- Prove2me | Theorems.hex_b4.hex_9c.Thm_N4Code_linAlpha5_n_zero
-- name    : N4Code.linAlpha5_n_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:09.936402+00:00
-- url     : https://prove2.me/theorems/b49c5535-196d-4e33-b60c-c9a315622ab5
-- title:
--   N4 Code: lin Alpha5 n zero
-- statement:
--   α⁵(n) = 0 for the linear change.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4556-L4565
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4556-L4565

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linAlpha5_n_zero {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) :
    linAlpha5 C t n = 0 := by sorry
