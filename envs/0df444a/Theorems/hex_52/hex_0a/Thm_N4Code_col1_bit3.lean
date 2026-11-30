-- Prove2me | Theorems.hex_52.hex_0a.Thm_N4Code_col1_bit3
-- name    : N4Code.col1_bit3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:28.278343+00:00
-- url     : https://prove2.me/theorems/520a4899-c85a-4218-9c22-e493ffa2fb59
-- title:
--   N4 Code: col1 bit3
-- statement:
--   The N4 Code construction uses the col1 bit3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L145-L145
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L145-L145

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.col1_bit3 : colBit ⟨3, by decide⟩ col1 = true := by sorry
