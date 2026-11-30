-- Prove2me | Theorems.hex_50.hex_af.Thm_N4Code_lm_case1
-- name    : N4Code.lm_case1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:29.384593+00:00
-- url     : https://prove2.me/theorems/50afb6c7-e5bd-5d5b-ac6b-2a77168e7db9
-- title:
--   N4 Code: lm case1
-- statement:
--   The N4 Code construction uses the lm case1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5262-L5337
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5262-L5337

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_case1 (C : Code n)
    (htot : totalCounts C {1,3,5,6} = n) (h1pos : 0 < count C 1)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧ (ClassI C' ∨ ClassII C' ∨ ClassIII C') := by sorry
