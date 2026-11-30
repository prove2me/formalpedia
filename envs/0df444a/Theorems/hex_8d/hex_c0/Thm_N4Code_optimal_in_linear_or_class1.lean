-- Prove2me | Theorems.hex_8d.hex_c0.Thm_N4Code_optimal_in_linear_or_class1
-- name    : N4Code.optimal_in_linear_or_class1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:42.914536+00:00
-- url     : https://prove2.me/theorems/8dc092e9-30ab-4685-a539-ab5cfa91cc1a
-- title:
--   N4 Code: optimal in linear or class1
-- statement:
--   Theorem `thm:two` (Theorem 1): for every crossover probability there is an optimal
--   (n,4) code that is linear or Class-I (paper §2.3, for n ≥ 2).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5686-L5696
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5686-L5696

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.optimal_in_linear_or_class1 (n : ℕ) (hn : 2 ≤ n) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : Code n, (IsLinear C ∨ ClassI C) ∧ OptimalAt C ε := by sorry
