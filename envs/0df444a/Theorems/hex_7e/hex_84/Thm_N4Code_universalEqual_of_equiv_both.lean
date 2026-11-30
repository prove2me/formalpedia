-- Prove2me | Theorems.hex_7e.hex_84.Thm_N4Code_universalEqual_of_equiv_both
-- name    : N4Code.universalEqual_of_equiv_both
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:06.892909+00:00
-- url     : https://prove2.me/theorems/7e845c5b-8708-4414-83e2-5f492fa36c40
-- title:
--   N4 Code: universal Equal of equiv both
-- statement:
--   Transport a role-swapped 3→5 comparison (roles (a,c,b)) to the
--   `linCode` form with `UniversalEqual` (used for the λ-equality of the two
--   ideals in the n = 3k and n = 3k+1 residues).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7681-L7688
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7681-L7688

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalEqual_of_equiv_both {n : ℕ} (C₁ C₁' C₂ C₂' : Code n)
    (h1 : Equivalent C₁ C₁') (h2 : Equivalent C₂ C₂') (h : UniversalEqual C₁' C₂') :
    UniversalEqual C₁ C₂ := by sorry
