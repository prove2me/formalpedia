-- Prove2me | Theorems.hex_8a.hex_5c.Thm_MindUploadOpen_NonEvasiveUnion_non_evasive_collapsible
-- name    : MindUploadOpen.NonEvasiveUnion.non_evasive_collapsible
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T23:04:15.171977+00:00
-- url     : https://prove2.me/theorems/8a5cbe9f-b90f-5430-8a34-75bd193aef7c
-- title:
--   Proposition 3.2 — From non-evasiveness to collapsibility
-- statement:
--   If a simplicial complex K on a nonempty finite label set V is non-evasive, then K collapses to the void complex.
-- source:
--   Jesus Aransay, Laureano Lamban, Julio Rubio, On the limitations of ROBDDs in deciding the evasiveness of Boolean functions, Discrete Mathematics Letters 16 (2025), 43-50, doi:10.47443/dml.2025.089, https://www.dmlett.com/archive/v16/DML25_v16_pp43-50.pdf . Proposition 3.2; also noted in Jeffs-Novik Section 2.1. The collapse relation is the finite closure of deleting a nonfacet free face and all faces containing it, as in the main source.

import Definitions.hex_f3.hex_87.Def_MOP_NonEvasiveUnion

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.AlexanderUnion
open MindUploadOpen.NonEvasiveUnion

theorem MindUploadOpen.NonEvasiveUnion.non_evasive_collapsible
    (n : ℕ) (V : Finset (Fin n)) (K : Code n) (hV : V.Nonempty)
    (hK : IsSimplicial K) (hGround : ∀ s ∈ K, s ⊆ V)
    (hN : NonEvasive V K) :
    Collapsible K := by
  sorry
