-- Prove2me | Theorems.hex_82.hex_45.Thm_N4Code_degenerate_to_linear_strict
-- name    : N4Code.degenerate_to_linear_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:16.648811+00:00
-- url     : https://prove2.me/theorems/82455c64-acf3-4956-9b92-89929ed73226
-- title:
--   N4 Code: degenerate to linear strict
-- statement:
--   The N4 Code construction uses the degenerate to linear strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4232-L4346
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4232-L4346

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.degenerate_to_linear_strict {n : ℕ} (C : Code n) (hn : 2 ≤ n) (h : totalCounts C {1,3,5,6} = n)
    (h1 : count C 1 = 0) (hnlin : ¬ IsLinear C) :
    ∃ C' : Code n, IsLinear C' ∧ UniversalStrictBetter C' C := by sorry
