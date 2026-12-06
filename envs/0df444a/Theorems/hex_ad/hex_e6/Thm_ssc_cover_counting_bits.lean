-- Prove2me | Theorems.hex_ad.hex_e6.Thm_ssc_cover_counting_bits
-- name    : ssc_cover_counting_bits
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:32.42414+00:00
-- url     : https://prove2.me/theorems/ade60fac-c33a-57da-87a0-d3679d5c3677
-- title:
--   Bit bound for every partial sum in a cover query
-- statement:
--   For any subset of the inclusion–exclusion terms, the absolute value of the signed subtotal is at most two raised to the combined sizes of the query universe and the allowed set family.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.4, canonical membership and counting queries, p. 8

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle

theorem ssc_cover_counting_bits {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m))
    (r : ℕ) (part : Finset (Finset (Fin n))) (visited : part⊆W.powerset) :
    |part.sum (fun D=>(-1:ℤ)^D.card*((J.filter (fun j=>Disjoint D (sets j))).card.choose r:ℤ))| ≤
      (2:ℤ)^(W.card+J.card) := by sorry
