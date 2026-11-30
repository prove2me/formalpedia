-- Prove2me | Theorems.hex_96.hex_fa.Thm_N4Code_n3_class1_types_155
-- name    : N4Code.n3_class1_types_155
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:24.510651+00:00
-- url     : https://prove2.me/theorems/96fa855f-582c-489c-8759-fe3e24847884
-- title:
--   N4 Code: n3 class1 types 155
-- statement:
--   Class-I with |1|=1, |5|=2 has columns only of types 1 and 5.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L983-L996
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L983-L996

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

theorem N4Code.n3_class1_types_155 (C : Code 3) (h : ClassI C) (h1 : count C 1 = 1) (h5 : count C 5 = 2) :
    ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 5 := by sorry
