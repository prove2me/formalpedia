-- Prove2me | Theorems.hex_bf.hex_19.Thm_ssc_ham_tour_edge_selection
-- name    : ssc_ham_tour_edge_selection
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:57.476208+00:00
-- url     : https://prove2.me/theorems/bf195a03-5969-5924-a4fa-3f81a22f9fb5
-- title:
--   Choosing labeled edges of a directed Hamiltonian cycle
-- statement:
--   Every directed Hamiltonian cycle of the projected digraph lifts to a subset of actual input labels with distinct heads and tails, both covering every vertex. Its edge relation is connected even for a one-vertex loop.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 10

import Definitions.hex_18.hex_52.Def_SscArcLabels

open Ssc Ssc.HamCuts

theorem ssc_ham_tour_edge_selection {m n : ℕ} (src dst : Fin m → Fin (n+1)) (root : Fin (n+1)) (G : Finset (Fin m))
    (tour : Hamiltonian (graphOf src dst G)) :
    ∃ S, Valid src dst G S ∧ S.image src=Finset.univ ∧ S.image dst=Finset.univ ∧
      Connected root (arcRelation src dst S) := by sorry
