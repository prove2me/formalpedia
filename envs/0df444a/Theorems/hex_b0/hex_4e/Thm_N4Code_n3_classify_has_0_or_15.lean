-- Prove2me | Theorems.hex_b0.hex_4e.Thm_N4Code_n3_classify_has_0_or_15
-- name    : N4Code.n3_classify_has_0_or_15
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:59.149323+00:00
-- url     : https://prove2.me/theorems/b04ebded-af5c-527e-ae49-67c8330ac71e
-- title:
--   N4 Code: n3 classify has 0 or 15
-- statement:
--   Strong n = 3 type-0/15 branch.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L662-L680
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L662-L680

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

theorem N4Code.n3_classify_has_0_or_15 (C : Code 3)
    (h : ∃ t : Fin 3, C t = col0 ∨ C t = col15) :
    InSet3 C ∨ StrictBetter3 C := by sorry
