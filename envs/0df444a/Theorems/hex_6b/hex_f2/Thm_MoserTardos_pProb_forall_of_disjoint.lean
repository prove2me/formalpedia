-- Prove2me | Theorems.hex_6b.hex_f2.Thm_MoserTardos_pProb_forall_of_disjoint
-- name    : MoserTardos.pProb_forall_of_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:36:54.869926+00:00
-- url     : https://prove2.me/theorems/6bf24dea-232f-5cb9-a34a-e185263c4c50
-- title:
--   Moser Tardos: p Prob forall of disjoint
-- statement:
--   **Independence.** Events determined by pairwise disjoint sets of coordinates are
--   independent.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean#L88-L119
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean#L88-L119

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] {Q : κ → α → ℝ}
open Classical

theorem MoserTardos.pProb_forall_of_disjoint (hQ : IsPMF Q) {V : Type*} (S : Finset V) (C : V → Finset κ)
    (hC : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (C v) (C w)) (A : V → (κ → α) → Prop)
    (hA : ∀ v T T', (∀ k ∈ C v, T k = T' k) → (A v T ↔ A v T')) :
    pProb Q (fun T => ∀ v ∈ S, A v T) = ∏ v ∈ S, pProb Q (A v) := by sorry
