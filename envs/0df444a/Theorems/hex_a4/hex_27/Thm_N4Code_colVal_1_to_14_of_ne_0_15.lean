-- Prove2me | Theorems.hex_a4.hex_27.Thm_N4Code_colVal_1_to_14_of_ne_0_15
-- name    : N4Code.colVal_1_to_14_of_ne_0_15
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:23.790226+00:00
-- url     : https://prove2.me/theorems/a427141f-83b9-4cdd-8f5c-94140dc0374e
-- title:
--   N4 Code: col Val 1 to 14 of ne 0 15
-- statement:
--   A column that is neither type 0 nor type 15 has value in 1..14.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1934-L1952
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1934-L1952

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

theorem N4Code.colVal_1_to_14_of_ne_0_15 {c : Column} (h0 : c ≠ col0) (h15 : c ≠ col15) :
    1 ≤ colVal c ∧ colVal c ≤ 14 := by sorry
