-- Prove2me | Theorems.hex_d4.hex_97.Thm_N4Code_class1_alpha3_cum_ge_a3xs
-- name    : N4Code.class1_alpha3_cum_ge_a3xs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:43:25.704706+00:00
-- url     : https://prove2.me/theorems/d497637d-284a-4466-bc72-6e78f8da6dea
-- title:
--   N4 Code: class1 alpha3 cum ge a3xs
-- statement:
--   Σ_{i=1..d} α³(i) ≥ the eq:a3xs binomial sum: the Y3-B region words
--   (w5 = |5|/2, 2w6 ≥ |6|, 2w1+|6| ≤ 2w6+|1|) all have dCode ≤ (n+1)/2 ≤ d,
--   so their count is a lower bound.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4539-L4615
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4539-L4615

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_alpha3_cum_ge_a3xs {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (_hpar35 : Even (count C 5) ↔ Even (count C 6))
    (_hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (_hodd1 : Odd (count C 1))
    (hd : (n + 1) / 2 ≤ d) :
    (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) ≥
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w6 ∈ Finset.Icc 0 (count C 6),
          if count C 6 ≤ 2 * w6 ∧ 2 * w1 + count C 6 ≤ 2 * w6 + count C 1 then
            Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
              Nat.choose (count C 6) w6
          else 0 := by sorry
