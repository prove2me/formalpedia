-- Prove2me | Theorems.hex_61.hex_4f.Thm_N4Code_exists_strict_better_of_not_equal
-- name    : N4Code.exists_strict_better_of_not_equal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:30:31.925076+00:00
-- url     : https://prove2.me/theorems/614f8760-9e27-4c90-966c-f3f266a0731e
-- title:
--   N4 Code: exists strict better of not equal
-- statement:
--   A code that is no worse than and not equal to another is strictly better at
--   some crossover probability.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4068-L4079
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4068-L4079

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.exists_strict_better_of_not_equal {n : ℕ} {D C : Code n}
    (hge : UniversalBetter D C) (hne : ¬ UniversalEqual D C) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ lambda D ε > lambda C ε := by sorry
