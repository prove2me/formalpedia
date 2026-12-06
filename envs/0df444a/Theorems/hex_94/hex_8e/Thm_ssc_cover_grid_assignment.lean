-- Prove2me | Theorems.hex_94.hex_8e.Thm_ssc_cover_grid_assignment
-- name    : ssc_cover_grid_assignment
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:30:56.763951+00:00
-- url     : https://prove2.me/theorems/948ef1d6-03b0-554f-b9e8-7c6059fba3f2
-- title:
--   Assignments of the Set Cover network
-- statement:
--   The network has a satisfying assignment exactly when its blocks have selections meeting the prescribed quotas, row costs and column requirements.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.2

import Definitions.hex_01.hex_20.Def_SscCoverGrid
open Ssc Ssc.D1 Ssc.CoverGrid

theorem ssc_cover_grid_assignment {n m z : ℕ} (D : CoverGrid.Data n m z) (s : ℕ)
    (allowed : ∀p q : Fin z,D.quota p.val q.val≤D.sizes p.val q.val) :
    0<PredicateNetwork.count CoverGate.gate (network D s) ↔
      ∃T : Selection D,(∀p q,(T p q).card=D.quota p.val q.val) ∧ (∀p,rowOK D T p) ∧ ∀q,colOK D T q := by sorry
