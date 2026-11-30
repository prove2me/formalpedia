-- Prove2me | Theorems.hex_c8.hex_61.Thm_N4Code_universalEqual_symm_of_equiv
-- name    : N4Code.universalEqual_symm_of_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:25:36.056794+00:00
-- url     : https://prove2.me/theorems/c8615273-eaf0-5dcc-b099-671d693e8e49
-- title:
--   N4 Code: universal Equal symm of equiv
-- statement:
--   Universal equality in the symmetric equivalence direction.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2482-L2485
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2482-L2485

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.universalEqual_symm_of_equiv {n : ℕ} (C C' : Code n) (h : Equivalent C C') :
    UniversalEqual C C' := by sorry
