-- Prove2me | Theorems.hex_bd.hex_77.Thm_N4Code_lin_cumulative_criterion
-- name    : N4Code.lin_cumulative_criterion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:26.099297+00:00
-- url     : https://prove2.me/theorems/bd779901-0312-4d77-9809-c471aa6aba29
-- title:
--   N4 Code: lin cumulative criterion
-- statement:
--   Corollary `cor:1` (Corollary 21) (1) for the 3 → 5 change: all Ψ_d = 0 ⇒ equal.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4842-L4873
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4842-L4873

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_cumulative_criterion {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col3) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (hΨ : ∀ d ∈ Finset.Icc 1 n, linPsi C t d = 0) : UniversalEqual C' C := by sorry
