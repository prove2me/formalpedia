-- Prove2me | Theorems.hex_5d.hex_6a.Thm_N4Code_word2_cases
-- name    : N4Code.word2_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:26.613909+00:00
-- url     : https://prove2.me/theorems/5d6a544c-591b-5637-92a8-d23e9b6edf2a
-- title:
--   N4 Code: word2 cases
-- statement:
--   Every 2-bit word is one of w00..w11.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L72-L73
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L72-L73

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

theorem N4Code.word2_cases : ∀ y : Word 2, y = w00 ∨ y = w01 ∨ y = w10 ∨ y = w11 := by sorry
