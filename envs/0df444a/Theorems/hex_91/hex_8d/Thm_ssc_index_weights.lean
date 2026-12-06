-- Prove2me | Theorems.hex_91.hex_8d.Thm_ssc_index_weights
-- name    : ssc_index_weights
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.522256+00:00
-- url     : https://prove2.me/theorems/918d7b3e-fe9e-5bd9-904d-fecfe839f0b5
-- title:
--   Index weights distinguish subfamilies and prioritize cardinality
-- statement:
--   The additive index weights distinguish every pair of subfamilies. Every subfamily with fewer sets has strictly lower weight. Thus the unique weight minimizer for a given union also minimizes its cardinality.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.1, canonical covers, p. 7

import Definitions.hex_9e.hex_cb.Def_SscFamilies

theorem ssc_index_weights (m : ℕ) :
    Function.Injective (fun S : Finset (Fin m) => S.sum Ssc.indexWeight) ∧
    ∀ S T : Finset (Fin m), S.card < T.card → S.sum Ssc.indexWeight < T.sum Ssc.indexWeight := by sorry
