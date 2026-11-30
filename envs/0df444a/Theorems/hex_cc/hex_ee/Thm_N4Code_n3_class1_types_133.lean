-- Prove2me | Theorems.hex_cc.hex_ee.Thm_N4Code_n3_class1_types_133
-- name    : N4Code.n3_class1_types_133
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:12.736068+00:00
-- url     : https://prove2.me/theorems/ccee5c5a-2d09-5ac8-9e01-cf40864f59da
-- title:
--   N4 Code: n3 class1 types 133
-- statement:
--   Class-I with |1|=1, |3|=2 has columns only of types 1 and 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L967-L980
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L967-L980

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

theorem N4Code.n3_class1_types_133 (C : Code 3) (h : ClassI C) (h1 : count C 1 = 1) (h3 : count C 3 = 2) :
    ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 := by sorry
