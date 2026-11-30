-- Prove2me | Theorems.hex_9b.hex_19.Thm_N4Code_n3_class1_equiv_111
-- name    : N4Code.n3_class1_equiv_111
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:36.877445+00:00
-- url     : https://prove2.me/theorems/9b19c3c8-e8f9-4bb1-ac3a-3f7000922a69
-- title:
--   N4 Code: n3 class1 equiv 111
-- statement:
--   The |1| = 3 Class-I code is (1,1,1) itself.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1033-L1047
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1033-L1047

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

theorem N4Code.n3_class1_equiv_111 (C : Code 3) (_h : ClassI C) (h1 : count C 1 = 3) :
    Equivalent C code111 := by sorry
