-- Prove2me | Theorems.hex_bb.hex_ef.Thm_ssc_ham_streamed_membership
-- name    : ssc_ham_streamed_membership
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:38:32.059361+00:00
-- url     : https://prove2.me/theorems/bbef6a33-1cba-54e8-ad54-7479ad19508c
-- title:
--   Correctness of the streamed membership test
-- statement:
--   The physical query returns true precisely for a minimum partial matching for some boundary connectivity pattern.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1

import Definitions.hex_77.hex_d7.Def_SscHamCheck
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.SetMask Ssc.HamCuts Ssc.HamCheck

theorem ssc_ham_streamed_membership {n m : ℕ} (src dst : Fin m→Fin n) (root : Fin n) (G S : Finset (Fin m)) :
    member (HamMasks.context src dst G) (write S)=true ↔ BoundaryMinimum src dst root G S := by sorry
