-- Prove2me | Theorems.hex_c4.hex_0e.Thm_N4Code_n3_representatives_optimal
-- name    : N4Code.n3_representatives_optimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:19.214071+00:00
-- url     : https://prove2.me/theorems/c40e364e-1c69-4e0c-9a47-e0927972bf88
-- title:
--   N4 Code: n3 representatives optimal
-- statement:
--   Every n=3 representative is universally optimal: it is at least as good as every code at
--   every crossover probability.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2294-L2313
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2294-L2313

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

theorem N4Code.n3_representatives_optimal (R : Code 3) (hR : InOptimal3 R) :
    ∀ D : Code 3, UniversalBetter R D := by sorry
