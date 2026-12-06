-- Prove2me | Theorems.hex_63.hex_ec.Thm_ssc_ham_hierarchy_network
-- name    : ssc_ham_hierarchy_network
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:45:06.13372+00:00
-- url     : https://prove2.me/theorems/63ecb87f-c5c8-5d3f-983a-3e6fef10ebb1
-- title:
--   Tours and accepting hierarchy networks
-- statement:
--   A graph on the padded vertex set is Hamiltonian exactly when one enumerated quota vector gives a satisfiable local network.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.2

import Definitions.hex_32.hex_36.Def_SscTourNative
import Definitions.hex_75.hex_22.Def_SscTourWitness
open Ssc.D1
open Ssc Ssc.TourHierarchy Ssc.TourPool Ssc.TourFields Ssc.TourSelection Ssc.TourGate Ssc.TourWitness

theorem ssc_ham_hierarchy_network {h z : ℕ} (E : Arcs (vertices h)) (hz : 0<z) :
    Hamiltonian E ↔ ∃j<2^TourQuota.guessWidth (vertices h) h z,
      TourNative.success (key (vertices h) h z (TourReach.word E)
        (AssignmentTask.cursor (TourQuota.guessWidth (vertices h) h z) j))=true := by sorry
