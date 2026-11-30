-- Prove2me | Theorems.hex_5d.hex_a7.Thm_N4Code_step_12
-- name    : N4Code.step_12
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:57.081785+00:00
-- url     : https://prove2.me/theorems/5da7a5e5-8852-5609-bda1-fbe7f3dce81f
-- title:
--   N4 Code: step 12
-- statement:
--   The N4 Code construction uses the step 12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2417-L2475
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2417-L2475

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.step_12 {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (h1pos : 0 < count C 1) (h2pos : 0 < count C 2) :
    ∃ C' : Code n, UniversalBetter C' C ∧ totalCounts C' {1,2,3,4,5,6} = n ∧
      count C' 1 + count C' 2 + count C' 4 < count C 1 + count C 2 + count C 4 := by sorry
