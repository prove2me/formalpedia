-- Prove2me | Theorems.hex_d5.hex_00.Thm_ssc_cover_priority_iff
-- name    : ssc_cover_priority_iff
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:31.540482+00:00
-- url     : https://prove2.me/theorems/d500043e-118b-565f-a1dd-54f9c9d83a29
-- title:
--   Cardinality and first difference characterize the canonical cover weights
-- statement:
--   A competing subfamily is lighter exactly when its size is smaller or it has equal size and selects the first differing set index.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.4, canonical membership and counting queries, p. 8

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle

theorem ssc_cover_priority_iff {m : ℕ} (S T : Finset (Fin m)) :
    T.sum Ssc.indexWeight < S.sum Ssc.indexWeight ↔
      T.card < S.card ∨ T.card=S.card ∧ ∃ i, Ssc.CoverOracle.earlierAt S T i := by sorry
