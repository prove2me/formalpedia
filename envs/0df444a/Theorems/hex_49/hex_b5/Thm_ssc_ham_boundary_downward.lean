-- Prove2me | Theorems.hex_49.hex_b5.Thm_ssc_ham_boundary_downward
-- name    : ssc_ham_boundary_downward
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:37.753644+00:00
-- url     : https://prove2.me/theorems/49b574c1-b86a-536e-b8e9-747cf1eef8ab
-- title:
--   Downward closure of minimum boundary representatives
-- statement:
--   Every subset of a minimum partial matching is itself a minimum partial matching for an appropriate boundary relation. The rest of the original edge set is incorporated in that relation.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 11

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries

open Ssc Ssc.HamCuts

theorem ssc_ham_boundary_downward {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) {G S T : Finset (Fin m)}
    (can : BoundaryMinimum src dst root G S) (sub : T⊆S) : BoundaryMinimum src dst root G T := by sorry
