-- Prove2me | Theorems.hex_53.hex_a6.Thm_ssc_ham_machine_budget
-- name    : ssc_ham_machine_budget
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:45:35.79158+00:00
-- url     : https://prove2.me/theorems/53a61f92-d41d-5ca8-8829-c1b3e6513ece
-- title:
--   A single graph decision machine
-- statement:
--   A fixed deterministic one-tape machine decides the normalized original graph with an explicit time charge and polynomial tape space.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem 1.2

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
import Definitions.hex_34.hex_01.Def_SscHamCheckRun
import Definitions.hex_08.hex_a5.Def_SscHamOriginal
import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Definitions.hex_75.hex_22.Def_SscTourWitness
import Definitions.hex_10.hex_fa.Def_SscVisitClock
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask Ssc.HamOriginal

theorem ssc_ham_machine_budget :
    ∃q,∃M : Machine q,∃c p : ℕ,0<c ∧ ∀(w : List Symbol) {n : ℕ} (E : Arcs (n+1)),
      Symbol.blank∉w → n+1≤w.length+2 → (n+1)*(n+1)≤w.length+2 →
      HamOriginal.norm (w.flatMap symbolBits)=HamMasks.context (HamExternal.src (n+1)) (HamExternal.dst (n+1)) (HamExternal.labels E) →
      ∃t,HaltsUsing M w (hamAnswer E) t ((w.length+2)^p) ∧ t≤(w.length+2)^p*totalCost E c := by sorry
