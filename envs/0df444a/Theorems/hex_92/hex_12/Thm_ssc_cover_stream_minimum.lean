-- Prove2me | Theorems.hex_92.hex_12.Thm_ssc_cover_stream_minimum
-- name    : ssc_cover_stream_minimum
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:36:38.460293+00:00
-- url     : https://prove2.me/theorems/9212b8f1-a1bd-5764-8ecb-c494282b7729
-- title:
--   Time and space of the entire Set Cover stream
-- statement:
--   A single finite-stack program calls the canonical sparsifier and the sparse solver, returns the optimum, and reuses polynomial workspace across the calls.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Sections 4.1 and 4.2

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Definitions.hex_67.hex_ed.Def_SscCoverExternal
import Definitions.hex_c1.hex_1a.Def_SscCoverOptimum
import Definitions.hex_0b.hex_e0.Def_SscCoverVisit
import Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Definitions.hex_10.hex_fa.Def_SscVisitClock
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask Ssc.CoverParameters

theorem ssc_cover_stream_minimum :
    ∃P : TapeTask.Program,∃e c : ℕ, 0<c ∧ ∀{n m k B R : ℕ} (sets : Fin m→Finset (Fin n)),
      (∀i,(sets i).card≤k) → 2≤B → (CoverExternal.config sets k).length≤B → n+1≤B → m≤B →
      CoverGuess.width n (groups n)≤B → 0<R →
      (∀C∈CoverOptimum.parts sets k,∀j<2^CoverGuess.width n (groups n),
        2^⌈(c:ℝ)*cspExponent (CoverNative.chosenInput (CoverRestrict.restricted sets C) (groupsPos n)
          (CoverMinimum.cursor n (groups n) j)).s⌉₊≤R) →
      let v := CoverOptimum.value sets (CoverOptimum.parts sets k) (n+1)
      let g := (d n m k)^(ell n)
      Executes P e B (g^2*2^(k*ell n)+g*(2^CoverGuess.width n (groups n)*R))
        (threeWords (CoverExternal.config sets k) (SetMask.write (∅:Finset (Fin m))) (natWord (n+1)))
        (threeWords (CoverExternal.config sets k) [] (natWord v)) ∧ v≤n+1 ∧ coverAnswer sets (CoverMinimum.finalValue n v) := by sorry
