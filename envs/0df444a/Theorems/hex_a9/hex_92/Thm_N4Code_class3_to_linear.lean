-- Prove2me | Theorems.hex_a9.hex_92.Thm_N4Code_class3_to_linear
-- name    : N4Code.class3_to_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:56.70426+00:00
-- url     : https://prove2.me/theorems/a992c72d-5c96-4692-a079-4681b68971e1
-- title:
--   N4 Code: class3 to linear
-- statement:
--   The N4 Code construction uses the class3 to linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3287-L3469
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3287-L3469

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.class3_to_linear {n : ℕ} (C : Code n) (h : ClassIII C) :
    ∃ C' : Code n, IsLinear C' ∧ UniversalEqual C' C ∧ count C' 1 = count C 1 - 1 := by sorry
