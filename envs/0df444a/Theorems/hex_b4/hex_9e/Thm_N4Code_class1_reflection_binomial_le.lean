-- Prove2me | Theorems.hex_b4.hex_9e.Thm_N4Code_class1_reflection_binomial_le
-- name    : N4Code.class1_reflection_binomial_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:05:23.762032+00:00
-- url     : https://prove2.me/theorems/b49ef6a4-feaf-4706-b538-a7664bd4308b
-- title:
--   N4 Code: class1 reflection binomial le
-- statement:
--   Reflection/`lemma:cli1` (Lemma 28) comparison for the paper's `thm:11` (Theorem 16) `n > 4`
--   branch: for `(w3,w6) ∈ W5`, the W5 binomial pair is no larger than the
--   reflected W3' pair (equality when `|3| = |6|`, strict when `|3| < |6|`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1928-L2007
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1928-L2007

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_reflection_binomial_le {n : ℕ} (C : Code n) (w3 w6 : ℕ)
    (hpar : Even (count C 3) ↔ Even (count C 6))
    (hle : count C 3 ≤ count C 6) (hpos : 0 < count C 3)
    (hsum : count C 3 + count C 6 + 2 ≤ 2 * (w3 + w6))
    (hdiff : 2 * w6 + count C 3 + 2 ≤ 2 * w3 + count C 6)
    (hw3le : w3 ≤ count C 3) :
    Nat.choose (count C 3) w3 * Nat.choose (count C 6) w6 ≤
      Nat.choose (count C 3) (w6 - (count C 6 - count C 3) / 2) *
        Nat.choose (count C 6) ((count C 6 - count C 3) / 2 + w3) := by sorry
