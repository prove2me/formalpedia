-- Prove2me | Theorems.hex_96.hex_3f.Thm_ssc_ham_sparse_workflow
-- name    : ssc_ham_sparse_workflow
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:45:11.162143+00:00
-- url     : https://prove2.me/theorems/963fc22e-60d9-5f61-97b7-0b64c7d3f832
-- title:
--   Physical solver for a sparse graph
-- statement:
--   Scan the choices at high-degree vertices and the quota choices while reusing the same work space.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.2

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Definitions.hex_e1.hex_59.Def_SscTourSearch
import Definitions.hex_10.hex_fa.Def_SscVisitClock
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask Ssc.TourSearch

theorem ssc_ham_sparse_workflow :
    ∃P : Program,∃e c : ℕ,0<c ∧ ∀{n B R : ℕ} (E : Arcs (n+1)) (a : Bool),
      let N := n+1
      let ctx := TourPlan.env N (TourReach.word E)
      2≤B → ctx.length≤B → 0<R →
      (∀j<2^TourPlan.guessWidth ctx,∀t<2^quotaBits N,
        let k := TourNative.changeGuess (TourPlan.child ctx (outerWord ctx j)) (quotaWord N t)
        2^⌈(c:ℝ)*cspExponent (TourNative.chosen k).s⌉₊≤R) →
      Executes P e B (2^TourPlan.guessWidth ctx*(2^quotaBits N*R))
        (threeWords ctx [] [a]) (threeWords ctx [] [a || result ctx]) := by sorry
