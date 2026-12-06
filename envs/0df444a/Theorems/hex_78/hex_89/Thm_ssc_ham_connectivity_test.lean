-- Prove2me | Theorems.hex_78.hex_89.Thm_ssc_ham_connectivity_test
-- name    : ssc_ham_connectivity_test
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:09.861816+00:00
-- url     : https://prove2.me/theorems/7889711c-b21e-580e-b9b6-10deaf1cfd86
-- title:
--   Boolean test for connectivity of a finite relation
-- statement:
--   The executable Boolean graph search returns true exactly when all vertices lie in the root component.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, membership in the minimum boundary family, p. 12

import Definitions.hex_31.hex_0d.Def_SscHamDecision

open Ssc Ssc.HamCuts

theorem ssc_ham_connectivity_test {V : Type*} [Fintype V] [DecidableEq V] (e : V→V→Bool) (root : V) :
    connectTest e root=true ↔ Connected root (fun x y=>e x y=true) := by sorry
