-- Prove2me | Theorems.hex_a8.hex_e7.Thm_ssc_ham_rooted_cut_count
-- name    : ssc_ham_rooted_cut_count
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:33.029396+00:00
-- url     : https://prove2.me/theorems/a8e74af9-a045-5ac3-b20f-1143723d6e34
-- title:
--   Cardinality of the rooted Boolean cuts
-- statement:
--   For a nonempty finite vertex set with a distinguished vertex, the number of Boolean colorings fixing that vertex to false is two to the number of remaining vertices.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 11

import Definitions.hex_b9.hex_7c.Def_SscHamCuts

open Ssc Ssc.HamCuts

theorem ssc_ham_rooted_cut_count {V : Type*} [Fintype V] (root : V) [Fintype (RootedCut root)] :
    Fintype.card (RootedCut root)=2^(Fintype.card V-1) := by sorry
