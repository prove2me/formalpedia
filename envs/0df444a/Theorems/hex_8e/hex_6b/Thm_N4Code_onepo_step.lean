-- Prove2me | Theorems.hex_8e.hex_6b.Thm_N4Code_onepo_step
-- name    : N4Code.onepo_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:40.470381+00:00
-- url     : https://prove2.me/theorems/8e6b96cb-0394-40aa-840f-fe9e4e659b7a
-- title:
--   N4 Code: onepo step
-- statement:
--   Single descent step of `cor:onepo` (Corollary 10).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3079-L3245
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3079-L3245

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.onepo_step {n : ℕ} (C : Code n)
    (h : totalCounts C {1,3,5,6} = n)
    (hnc1 : ¬ ClassI C) (h1pos : 0 < count C 1) :
    ∃ C₁ : Code n, UniversalBetter C₁ C ∧ totalCounts C₁ {1,3,5,6} = n ∧
      count C₁ 1 = count C 1 - 1 ∧ (count C 1 = 1 → IsLinear C₁) := by sorry
