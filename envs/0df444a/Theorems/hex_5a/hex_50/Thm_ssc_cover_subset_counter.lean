-- Prove2me | Theorems.hex_5a.hex_50.Thm_ssc_cover_subset_counter
-- name    : ssc_cover_subset_counter
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:13.280608+00:00
-- url     : https://prove2.me/theorems/5a50ee0f-11ef-54b9-ab17-58585227cb60
-- title:
--   A one-tape counter visits every subset of a cover query
-- statement:
--   Each query-universe subset is decoded from its word seen during one concrete TM traversal. The theorem bounds the time to each such word, total traversal transitions and the complete tape interval.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.4, canonical membership and counting queries, p. 8

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle
import Definitions.hex_9b.hex_b7.Def_SscCounter

theorem ssc_cover_subset_counter {n : ℕ} (W : Finset (Fin n)) :
    (∀ D⊆W,
      let word := (W.sort (·≤·)).map (fun j=>decide (j∈D))
      Ssc.CoverOracle.decodeSubset (W.sort (·≤·)) word=D ∧
      ∃ t≤1+(3*W.card+4)*Ssc.bitsValue word,
        Ssc.after Ssc.assignmentCounter (Ssc.counterInput W.card) t=some (Ssc.counterVisit word)) ∧
    ∃ t≤(3*W.card+4)*2^W.card+1,
      Ssc.HaltsUsing Ssc.assignmentCounter (Ssc.counterInput W.card) (fun bits=>bits=[]) t (W.card+2) := by sorry
