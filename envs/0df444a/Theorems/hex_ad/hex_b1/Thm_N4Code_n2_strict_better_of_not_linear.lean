-- Prove2me | Theorems.hex_ad.hex_b1.Thm_N4Code_n2_strict_better_of_not_linear
-- name    : N4Code.n2_strict_better_of_not_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:41.673642+00:00
-- url     : https://prove2.me/theorems/adb126ee-0db4-57cf-abad-ee6c43d7f831
-- title:
--   N4 Code: n2 strict better of not linear
-- statement:
--   Strong n = 2 branch of Theorem `thm:n8` (Theorem 5): if a `(2,4)` code is not
--   equivalent to a linear code, then some code is universally strictly better than it.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L262-L268
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L262-L268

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

theorem N4Code.n2_strict_better_of_not_linear (C : Code 2)
    (hnot : ∀ C' : Code 2, Equivalent C C' → ¬ IsLinear C') :
    ∃ D : Code 2, UniversalStrictBetter D C := by sorry
