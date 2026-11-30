-- Prove2me | Theorems.hex_a2.hex_61.Thm_N4Code_reduce_to_linear_or_class1
-- name    : N4Code.reduce_to_linear_or_class1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:48.190916+00:00
-- url     : https://prove2.me/theorems/a2612987-9aa3-5ab2-a9c7-36a276955d7b
-- title:
--   N4 Code: reduce to linear or class1
-- statement:
--   Every code is no worse than a linear or Class-I code (the core reduction of
--   `thm:two` (Theorem 1); `2 ≤ n` matches the paper's standing blocklength assumption).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4012-L4033
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4012-L4033

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.reduce_to_linear_or_class1 {n : ℕ} (hn : 2 ≤ n) (C : Code n) :
    ∃ C' : Code n, (IsLinear C' ∨ ClassI C') ∧ UniversalBetter C' C := by sorry
