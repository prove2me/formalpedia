-- Prove2me | Theorems.hex_cd.hex_57.Thm_ssc_ham_boundary_fiber
-- name    : ssc_ham_boundary_fiber
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:43.338696+00:00
-- url     : https://prove2.me/theorems/cd57712c-e337-5950-845e-54bb683eadcf
-- title:
--   Number of minimum representatives for fixed tail and head sets
-- statement:
--   For fixed tail set A and head set B with nonempty union, at most two to the power |A union B| minus one distinct edge sets are minimum boundary representatives.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 11

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries

open Ssc Ssc.HamCuts

theorem ssc_ham_boundary_fiber {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G : Finset (Fin m))
    (A B : Finset (Fin n)) (active : (A∪B).Nonempty) (F : Finset (Finset (Fin m)))
    (chosen : ∀ S∈F, BoundaryMinimum src dst root G S)
    (tails : ∀ S∈F, S.image src=A) (heads : ∀ S∈F, S.image dst=B) :
    F.card ≤ 2^((A∪B).card-1) := by sorry
