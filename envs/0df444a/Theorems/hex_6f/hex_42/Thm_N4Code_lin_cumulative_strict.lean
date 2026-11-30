-- Prove2me | Theorems.hex_6f.hex_42.Thm_N4Code_lin_cumulative_strict
-- name    : N4Code.lin_cumulative_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:28.050782+00:00
-- url     : https://prove2.me/theorems/6f4237fe-70c4-5d93-9ef7-81c1b4680c5d
-- title:
--   N4 Code: lin cumulative strict
-- statement:
--   Corollary `cor:1` (Corollary 21) (2) for the 3 → 5 change: Ψ_d ≥ 0 and some Ψ_d > 0 ⇒ strict.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4876-L4970
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4876-L4970

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_cumulative_strict {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col3) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (hge : ∀ d ∈ Finset.Icc 1 n, linPsi C t d ≥ 0)
    (hgt : ∃ d ∈ Finset.Icc 1 n, linPsi C t d > 0) :
    UniversalStrictBetter C' C := by sorry
