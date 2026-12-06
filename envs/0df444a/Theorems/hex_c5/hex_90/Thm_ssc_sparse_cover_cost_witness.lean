-- Prove2me | Theorems.hex_c5.hex_90.Thm_ssc_sparse_cover_cost_witness
-- name    : ssc_sparse_cover_cost_witness
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:34:46.717517+00:00
-- url     : https://prove2.me/theorems/c59096aa-4159-5796-86a7-f5153a1a4e27
-- title:
--   Optimal covers represented by the sparse networks
-- statement:
--   A cover within the specified budget exists exactly when an accepted tuple of row and block counts meets that budget.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.2, Lemma 4.5

import Definitions.hex_c7.hex_35.Def_SscCoverScore
open Ssc Ssc.CoverGrid Ssc.CoverProjection

theorem ssc_sparse_cover_cost_witness {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (r : ℕ) :
    (∃S : Finset (Fin m),covered sets S=Finset.univ ∧ S.card≤r) ↔
      ∃j<2^CoverGuess.width n z,let w := AssignmentTask.cursor (CoverGuess.width n z) j
        CoverScore.accepted sets hz w ∧ CoverScore.amount (CoverScore.key sets z w)≤r := by sorry
