-- Prove2me | Theorems.hex_a9.hex_8d.Thm_ssc_ham_boundary_check
-- name    : ssc_ham_boundary_check
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:10.654273+00:00
-- url     : https://prove2.me/theorems/a98d923f-83aa-5abf-b2df-0a7f39bfdb42
-- title:
--   Executable membership in the Hamiltonicity sparsification family
-- statement:
--   For every input graph and set of labels, the executable boundary check returns true exactly for minimum representatives. It includes the empty set and rejects invalid nonempty partial matchings.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, membership in the minimum boundary family, p. 12

import Definitions.hex_31.hex_0d.Def_SscHamDecision

open Ssc Ssc.HamCuts

theorem ssc_ham_boundary_check {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G S : Finset (Fin m)) :
    boundaryCheck src dst G S=true ↔ BoundaryMinimum src dst root G S := by sorry
