-- Prove2me | Theorems.hex_94.hex_4f.Thm_N4Code_class1_eq5_le_a3xs
-- name    : N4Code.class1_eq5_le_a3xs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:54:05.491152+00:00
-- url     : https://prove2.me/theorems/944f49eb-ed36-4997-ab9a-332e9e2ca5c9
-- title:
--   N4 Code: class1 eq5 le a3xs
-- statement:
--   The eq:5 region is contained in the eq:a3xs region, so the binomial sum
--   is no larger (the paper's final comparison; `2w6 ≥ |6|+2` absorbs the slack).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4619-L4645
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4619-L4645

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_eq5_le_a3xs {n : ℕ} (C : Code n) :
    (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
        if count C 6 + 2 ≤ 2 * w6 ∧ 2 * w1 + 2 * w6 ≤ count C 1 + count C 6 then
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
            Nat.choose (count C 6) w6
        else 0) ≤
      (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
        if count C 6 ≤ 2 * w6 ∧ 2 * w1 + count C 6 ≤ 2 * w6 + count C 1 then
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
            Nat.choose (count C 6) w6
        else 0) := by sorry
