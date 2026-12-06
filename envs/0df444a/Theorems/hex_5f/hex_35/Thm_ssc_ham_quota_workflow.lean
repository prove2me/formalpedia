-- Prove2me | Theorems.hex_5f.hex_35.Thm_ssc_ham_quota_workflow
-- name    : ssc_ham_quota_workflow
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:44:46.182187+00:00
-- url     : https://prove2.me/theorems/5f351b59-f590-5825-9dda-a34e832c38f9
-- title:
--   Physical search over quota vectors
-- statement:
--   One program scans quota words, calls the contraction machine and accumulates their disjunction within the stated resource bound.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.2

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Definitions.hex_f1.hex_02.Def_SscTourCall
import Definitions.hex_32.hex_36.Def_SscTourNative
import Definitions.hex_10.hex_fa.Def_SscVisitClock
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask

theorem ssc_ham_quota_workflow :
    ∃P : Program,∃e c : ℕ,0<c ∧ ∀{B R : ℕ} (ctx : List Bool) (seed : Bool),
      2≤B → ctx.length≤B → 0<R →
      (∀j<2^TourNative.bits ctx,let w := AssignmentTask.cursor (TourNative.bits ctx) j
        2^⌈(c:ℝ)*cspExponent (TourNative.chosen (TourNative.changeGuess ctx w)).s⌉₊≤R) →
      Executes P e B (2^TourNative.bits ctx*R) (threeWords ctx [] [seed])
        (threeWords ctx [] [seed || TourNative.result ctx]) := by sorry
