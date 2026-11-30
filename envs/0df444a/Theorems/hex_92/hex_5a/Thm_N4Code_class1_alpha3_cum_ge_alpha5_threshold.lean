-- Prove2me | Theorems.hex_92.hex_5a.Thm_N4Code_class1_alpha3_cum_ge_alpha5_threshold
-- name    : N4Code.class1_alpha3_cum_ge_alpha5_threshold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:43:54.698344+00:00
-- url     : https://prove2.me/theorems/925ad10b-8c7b-4bff-aeea-7479d7da4a72
-- title:
--   N4 Code: class1 alpha3 cum ge alpha5 threshold
-- statement:
--   Class-I-a binomial core of `thm:301` (Theorem 17): with |3| = 0 and d ≥ (n+1)/2,
--   Σ_{i≤d} α³(i) ≥ α⁵((n−1)/2).  The eq. sa_2/eq. 5 upper bound for α⁵, the
--   eq. a3xs lower bound for Σα³, and the region containment are all proved.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4650-L4675
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4650-L4675

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_alpha3_cum_ge_alpha5_threshold {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd1 : Odd (count C 1))
    (hd : (n + 1) / 2 ≤ d) :
    (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) ≥ alpha5 C t ((n - 1) / 2) := by sorry
