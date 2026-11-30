-- Prove2me | Theorems.hex_6f.hex_48.Thm_N4Code_n3_class1_equiv_155
-- name    : N4Code.n3_class1_equiv_155
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:26.271702+00:00
-- url     : https://prove2.me/theorems/6f4803a7-dfac-478a-ae53-55bc9cf7fcee
-- title:
--   N4 Code: n3 class1 equiv 155
-- statement:
--   The |5| = 2 variant of Class-I is equivalent to (1,5,5).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1022-L1024
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1022-L1024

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

theorem N4Code.n3_class1_equiv_155 (C : Code 3) (h : ClassI C) (h1 : count C 1 = 1) (h5 : count C 5 = 2) :
    Equivalent C code155 := by sorry
