-- Prove2me | Theorems.hex_84.hex_b5.Thm_ssc_ham_small_partial_matchings
-- name    : ssc_ham_small_partial_matchings
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:43.183727+00:00
-- url     : https://prove2.me/theorems/84b5e821-7588-53c6-afd0-3802820af79c
-- title:
--   Strict small-member bound from the cut ranks
-- statement:
--   For positive ell at most half the number of vertices, the number of minimum representatives of size at most ell is strictly below binom(n,ell) squared times four to the ell.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 11

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries

open Ssc Ssc.HamCuts

theorem ssc_ham_small_partial_matchings {m n ell : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G : Finset (Fin m))
    (pos : 0<ell) (half : ell≤n/2) (F : Finset (Finset (Fin m)))
    (chosen : ∀ S∈F, BoundaryMinimum src dst root G S) (size : ∀ S∈F, S.card≤ell) :
    F.card < (n.choose ell)^2 * 4^ell := by sorry
