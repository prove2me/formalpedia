-- Prove2me | Theorems.hex_ae.hex_55.Thm_N4Code_n3_inSet_universalEqual_linear120
-- name    : N4Code.n3_inSet_universalEqual_linear120
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:42.186537+00:00
-- url     : https://prove2.me/theorems/ae556f6e-8684-4f8f-87b3-999df9125f80
-- title:
--   N4 Code: n3 in Set universal Equal linear120
-- statement:
--   Every n=3 code equivalent to one of the five representatives has the same performance
--   as `linearCode 1 2 0`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2279-L2290
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2279-L2290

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

theorem N4Code.n3_inSet_universalEqual_linear120 {C : Code 3} (h : InSet3 C) :
    UniversalEqual C (linearCode 1 2 0) := by sorry
