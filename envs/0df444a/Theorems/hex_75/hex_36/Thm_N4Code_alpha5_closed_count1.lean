-- Prove2me | Theorems.hex_75.hex_36.Thm_N4Code_alpha5_closed_count1
-- name    : N4Code.alpha5_closed_count1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:35:20.295256+00:00
-- url     : https://prove2.me/theorems/7536c98b-3674-4155-937c-212fe5cfbe4b
-- title:
--   N4 Code: alpha5 closed count1
-- statement:
--   The N4 Code construction uses the alpha5 closed count1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L620-L730
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L620-L730

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha5_closed_count1 {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1) :
    alpha5 C t d =
      ∑ w3 ∈ Finset.Icc 0 (count C 3),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y5WeightCond C w3 w5 w6 ∧ dRow3WeightEq C w3 w5 w6 d then
              Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by sorry
