-- Prove2me | Theorems.hex_93.hex_98.Thm_N4Code_testBit3_eq_false_of_le7
-- name    : N4Code.testBit3_eq_false_of_le7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:42.118035+00:00
-- url     : https://prove2.me/theorems/9398b774-ffa0-457c-9983-de0354f628ca
-- title:
--   N4 Code: test Bit3 eq false of le7
-- statement:
--   A number at most 7 has bit 3 cleared.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1709-L1710
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1709-L1710

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.testBit3_eq_false_of_le7 (v : ℕ) (h : v ≤ 7) : v.testBit 3 = false := by sorry
