-- Prove2me | Theorems.hex_91.hex_29.Thm_N4Code_residue_zero_column_dominated
-- name    : N4Code.residue_zero_column_dominated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:54.053738+00:00
-- url     : https://prove2.me/theorems/9129d6c2-43a3-4d6a-9a0c-51033eed6a92
-- title:
--   N4 Code: residue zero column dominated
-- statement:
--   `thm:linearopt` (Theorem 2) zero-column reduction: given two λ-equal linear ideals
--   with non-all-odd counts and an engine covering every non-equivalent
--   3/5/6-only code, any linear code with a zero column is strictly dominated by
--   both ideals (via `linear_zero_to_nozero`, the strict chain, and the all-odd
--   contradictions).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10507-L10595
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L10507-L10595

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.residue_zero_column_dominated {n : ℕ} (I1 I2 : Code n)
    (hlinI1 : IsLinear I1) (hlinI2 : IsLinear I2)
    (hEqI : UniversalEqual I1 I2)
    (hnot1 : ¬ (Odd (count I1 3) ∧ Odd (count I1 5) ∧ Odd (count I1 6)))
    (hnot2 : ¬ (Odd (count I2 3) ∧ Odd (count I2 5) ∧ Odd (count I2 6)))
    (engine : ∀ a b c : ℕ, ∀ hsum : a + b + c = n,
        ¬ Equivalent I1 (linCode a b c hsum) → ¬ Equivalent I2 (linCode a b c hsum) →
          UniversalStrictBetter I1 (linCode a b c hsum) ∧
          UniversalStrictBetter I2 (linCode a b c hsum))
    {D : Code n} (hlin : IsLinear D) (hz : 1 ≤ count D 0)
    (_hne1 : ¬ Equivalent I1 D) (_hne2 : ¬ Equivalent I2 D) :
    UniversalStrictBetter I1 D ∧ UniversalStrictBetter I2 D := by sorry
