-- Prove2me | Theorems.hex_92.hex_a9.Thm_ssc_ham_flood_closure
-- name    : ssc_ham_flood_closure
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:10.723137+00:00
-- url     : https://prove2.me/theorems/92a9c39f-5f31-51bf-8729-0898f1ef9377
-- title:
--   Finite graph search computes equivalence closure
-- statement:
--   On any finite vertex type the expansion routine run for the vertex count returns exactly those vertices connected to the root by forward or backward input edges.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, membership in the minimum boundary family, p. 12

import Definitions.hex_31.hex_0d.Def_SscHamDecision

open Ssc Ssc.HamCuts

theorem ssc_ham_flood_closure {V : Type*} [Fintype V] [DecidableEq V] (e : V→V→Bool) (root : V) (v : V) :
    v ∈ flood e root (Fintype.card V) ↔ Relation.EqvGen (fun x y=>e x y=true) root v := by sorry
