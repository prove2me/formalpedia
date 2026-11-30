-- Prove2me | Theorems.hex_b9.hex_2c.Thm_N4Code_classify3_of_equiv
-- name    : N4Code.classify3_of_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:19.424788+00:00
-- url     : https://prove2.me/theorems/b92ce796-afca-479a-964b-43809ba655c1
-- title:
--   N4 Code: classify3 of equiv
-- statement:
--   Lift the n=3 classification disjunction along an equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L638-L643
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L638-L643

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

theorem N4Code.classify3_of_equiv {C Ct : Code 3} (hEq : Equivalent C Ct)
    (h : InSet3 Ct ∨ StrictBetter3 Ct) :
    InSet3 C ∨ StrictBetter3 C := by sorry
