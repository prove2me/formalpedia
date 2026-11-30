-- Prove2me | Theorems.hex_93.hex_86.Thm_N4Code_exists_ne_fin
-- name    : N4Code.exists_ne_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:07.552512+00:00
-- url     : https://prove2.me/theorems/9386c5e1-4536-424f-8556-3327a8716307
-- title:
--   N4 Code: exists ne fin
-- statement:
--   The N4 Code construction uses the exists ne fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4124-L4133
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4124-L4133

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (t : Fin n) : ∃ u : Fin n, u ≠ t := by sorry
