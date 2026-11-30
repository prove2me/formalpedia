-- Prove2me | Theorems.hex_ab.hex_db.Thm_N4Code_class1_of2_le_sa5
-- name    : N4Code.class1_of2_le_sa5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:46.311592+00:00
-- url     : https://prove2.me/theorems/abdbb925-608b-427b-b73c-833c6acdfd41
-- title:
--   N4 Code: class1 of2 le sa5
-- statement:
--   The eq:of2 region is contained in the eq:sa_5 region (`2w6 ≥ |6|+1` and
--   `2w1+2w6 ≤ |1|+|6|` imply `2w1+|6|+1 ≤ 2w6+|1|`; this is the comparison
--   behind eq. of5), so the binomial sum is no larger.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6340-L6368
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6340-L6368

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_of2_le_sa5 {n : ℕ} (C : Code n) :
    (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
        if count C 6 + 1 ≤ 2 * w6 ∧ 2 * w1 + 2 * w6 ≤ count C 1 + count C 6 then
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 + 1) / 2) *
            Nat.choose (count C 6) w6
        else 0) ≤
      (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
        if count C 6 ≤ 2 * w6 + 1 ∧ 2 * w1 + count C 6 + 1 ≤ 2 * w6 + count C 1 then
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 + 1) / 2) *
            Nat.choose (count C 6) w6
        else 0) := by sorry
