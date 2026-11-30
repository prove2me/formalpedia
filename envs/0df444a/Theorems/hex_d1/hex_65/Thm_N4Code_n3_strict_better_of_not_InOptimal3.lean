-- Prove2me | Theorems.hex_d1.hex_65.Thm_N4Code_n3_strict_better_of_not_InOptimal3
-- name    : N4Code.n3_strict_better_of_not_InOptimal3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:20.363937+00:00
-- url     : https://prove2.me/theorems/d1653bbb-6153-4eab-af0c-5eabb9907647
-- title:
--   N4 Code: n3 strict better of not In Optimal3
-- statement:
--   Strong n = 3 branch of Theorem `thm:n8` (Theorem 5): if a `(3,4)` code is not
--   equivalent to one of the five codes, then some code is universally strictly better.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2253-L2259
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2253-L2259

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.n3_strict_better_of_not_InOptimal3 (C : Code 3)
    (hnot : ∀ C' : Code 3, Equivalent C C' → ¬ InOptimal3 C') :
    StrictBetter3 C := by sorry
