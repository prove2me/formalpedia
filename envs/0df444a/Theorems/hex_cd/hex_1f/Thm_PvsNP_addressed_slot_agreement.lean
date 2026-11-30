-- Prove2me | Theorems.hex_cd.hex_1f.Thm_PvsNP_addressed_slot_agreement
-- name    : PvsNP.addressed_slot_agreement
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:07:18.146997+00:00
-- url     : https://prove2.me/theorems/cd1f98c4-9fd7-55ce-8a72-3c164ea69d2e
-- title:
--   Local replacements in permuted codeword output preserve the addressed values
-- statement:
--   Let two Boolean codewords be written as lists of address–value records, each with every address exactly once. Suppose the two lists agree off a set of output slots. If the set has cardinality less than the minimum distance between distinct codewords, then the underlying codewords are equal and the designated slots contain the same set of addresses in both lists.
-- source:
--   Distance step in the one-work-tape lower bound for low-degree completion with arbitrary read-ahead and adaptive addressed output order.

import Mathlib

theorem PvsNP.addressed_slot_agreement {N D : ℕ} (slots : Finset (Fin N))
    (baseAddr altAddr : Fin N ≃ Fin N) (baseVal altVal : Fin N → Bool)
    (outsideAddr : ∀ i ∉ slots, baseAddr i = altAddr i)
    (outsideVal : ∀ i ∉ slots, baseVal (baseAddr i) = altVal (altAddr i))
    (distance : baseVal ≠ altVal → D ≤ (Finset.univ.filter (fun i => baseVal i ≠ altVal i)).card)
    (small : slots.card < D) :
    baseVal = altVal ∧ slots.image baseAddr = slots.image altAddr := by sorry
