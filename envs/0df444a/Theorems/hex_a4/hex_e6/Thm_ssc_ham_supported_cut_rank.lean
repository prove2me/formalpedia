-- Prove2me | Theorems.hex_a4.hex_e6.Thm_ssc_ham_supported_cut_rank
-- name    : ssc_ham_supported_cut_rank
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:32.048707+00:00
-- url     : https://prove2.me/theorems/a4e69889-1b00-5cf7-b221-822e61393a22
-- title:
--   Rank bound for edge relations supported on a finite vertex set
-- statement:
--   If all row edges come from a set of h vertices, arbitrary column relations on the full graph give a binary connectivity table of rank at most two to the h minus one exponent.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 11

import Definitions.hex_b9.hex_7c.Def_SscHamCuts

open Ssc Ssc.HamCuts

theorem ssc_ham_supported_cut_rank {V U R C : Type*} [Fintype V] [Fintype U] [Fintype R] [Fintype C]
    (p : U → V) (root : U) (rows : R → EdgeRelation U) (cols : C → EdgeRelation V) :
    (table (p root) (fun i => embedRelation p (rows i)) cols).rank ≤ 2^(Fintype.card U-1) := by sorry
