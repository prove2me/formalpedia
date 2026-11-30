-- Prove2me | Theorems.hex_91.hex_df.Thm_N4Code_alpha5_c3zero_le_eq5
-- name    : N4Code.alpha5_c3zero_le_eq5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:45:30.698202+00:00
-- url     : https://prove2.me/theorems/91dfd6d7-a423-4bba-83d4-6fb16b413ee9
-- title:
--   N4 Code: alpha5 c3zero le eq5
-- statement:
--   α⁵((n−1)/2) ≤ the eq:5 binomial sum (with w1′ = |1|−w1+1 reindexed to
--   w1): the Y5 equation collapses the w5-sum (uniqueness), `choose_le_middle`
--   bounds each binomial, and the substitution makes the region an upper bound.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4277-L4398
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4277-L4398

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha5_c3zero_le_eq5 {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (_hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (_hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (_hodd1 : Odd (count C 1)) :
    alpha5 C t ((n - 1) / 2) ≤
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w6 ∈ Finset.Icc 0 (count C 6),
          if count C 6 + 2 ≤ 2 * w6 ∧ 2 * w1 + 2 * w6 ≤ count C 1 + count C 6 then
            Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
              Nat.choose (count C 6) w6
          else 0 := by sorry
