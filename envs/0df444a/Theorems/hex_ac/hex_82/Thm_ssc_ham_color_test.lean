-- Prove2me | Theorems.hex_ac.hex_82.Thm_ssc_ham_color_test
-- name    : ssc_ham_color_test
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:09.060126+00:00
-- url     : https://prove2.me/theorems/ac827e08-9d62-5adb-b726-3d5a261a0790
-- title:
--   Verification of an individual boundary-color witness
-- statement:
--   The executable per-color test checks connectivity and least weight against precisely the valid same-footprint competitors. It suffices to check subsets of the queried cardinality.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, membership in the minimum boundary family, p. 12

import Definitions.hex_31.hex_0d.Def_SscHamDecision

open Ssc Ssc.HamCuts

theorem ssc_ham_color_test {m n : ℕ} (src dst : Fin m → Fin n) (G S : Finset (Fin m))
    (v : Valid src dst G S) (a : terminals src dst S) (c : terminals src dst S → terminals src dst S) :
    testColor src dst G S a c=true ↔ boundaryTest src dst G S a c := by sorry
