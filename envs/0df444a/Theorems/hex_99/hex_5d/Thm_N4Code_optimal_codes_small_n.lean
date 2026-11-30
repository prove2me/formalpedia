-- Prove2me | Theorems.hex_99.hex_5d.Thm_N4Code_optimal_codes_small_n
-- name    : N4Code.optimal_codes_small_n
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:54.089701+00:00
-- url     : https://prove2.me/theorems/995d2cd6-1554-459a-866d-e3a550f3ef24
-- title:
--   N4 Code: optimal codes small n
-- statement:
--   Theorem `thm:n8` (Theorem 5): for 2 ≤ n ≤ 8, n ≠ 3, all optimal codes are equivalent
--   to linear codes; for n = 3 the optimal codes are exactly the five listed
--   codes and their equivalents (`InOptimal3`, eq. (eq:2)).  The n = 2 case is a
--   direct row-distinctness argument, the n = 3 case is the explicit five-code
--   classification, and 4 ≤ n ≤ 8 uses the strengthened
--   `thm:condition_optimalcode` (Theorem 4) with the
--   hypothesis verified by `class1_cond_n_le8` (`thm:301` (Theorem 17)).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2336-L2352
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2336-L2352

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.optimal_codes_small_n (n : ℕ) (hn2 : 2 ≤ n) (hn8 : n ≤ 8) :
    (n ≠ 3 → ∀ C : Code n,
      (∀ C' : Code n, Equivalent C C' → ¬ IsLinear C') →
        ∃ D : Code n, UniversalStrictBetter D C) ∧
      (n = 3 → ∀ C : Code 3,
        (∀ C' : Code 3, Equivalent C C' → ¬ InOptimal3 C') →
          ∃ D : Code 3, UniversalStrictBetter D C) := by sorry
