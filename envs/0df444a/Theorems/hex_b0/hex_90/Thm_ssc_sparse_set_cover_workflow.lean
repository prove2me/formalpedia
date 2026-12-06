-- Prove2me | Theorems.hex_b0.hex_90.Thm_ssc_sparse_set_cover_workflow
-- name    : ssc_sparse_set_cover_workflow
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:36:39.926892+00:00
-- url     : https://prove2.me/theorems/b090c185-d9be-553a-892d-ed4361ce33e6
-- title:
--   Physical solver for the sparse instances
-- statement:
--   Scanning the guesses and invoking contraction returns the optimum while using polynomial space. Its time is the number of guesses times the largest per-guess charge and a polynomial factor.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.2, Lemma 4.5

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Definitions.hex_76.hex_0e.Def_SscCoverScan
import Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Definitions.hex_10.hex_fa.Def_SscVisitClock
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask

theorem ssc_sparse_set_cover_workflow :
    ∃Q : TapeTask.Program,∃e c : ℕ,0<c ∧ ∀{n m z B a fee : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z),
      2≤B → (CoverNative.env sets z).length≤B → CoverGuess.width n z≤B → a≤B → 0<fee →
      (∀j<2^CoverGuess.width n z,2^⌈(c:ℝ)*cspExponent (CoverNative.chosenInput sets hz (CoverMinimum.cursor n z j)).s⌉₊≤fee) →
      let answer := CoverMinimum.seen sets hz a (2^CoverGuess.width n z)
      Executes Q e B (2^CoverGuess.width n z*fee) (threeWords (CoverNative.env sets z) [] (natWord a))
        (threeWords (CoverNative.env sets z) [] (natWord answer)) ∧
      answer≤a ∧ ∀r,answer≤r ↔ a≤r ∨ CoverMinimum.budget sets r := by sorry
