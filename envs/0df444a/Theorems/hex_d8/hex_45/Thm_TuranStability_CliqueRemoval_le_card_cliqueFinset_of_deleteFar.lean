-- Prove2me | Theorems.hex_d8.hex_45.Thm_TuranStability_CliqueRemoval_le_card_cliqueFinset_of_deleteFar
-- name    : TuranStability.CliqueRemoval.le_card_cliqueFinset_of_deleteFar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:04:56.818537+00:00
-- url     : https://prove2.me/theorems/d8454016-b6db-5277-8aca-4ebd70b1fe67
-- title:
--   Clique Removal: le card clique Finset of delete Far
-- statement:
--   **Clique removal lemma, far form.** For every `r` and `ε > 0` there is `δ > 0` such that a
--   finite graph on `n` vertices that is `ε n²`-far from being `K_r`-free (in the sense of Mathlib's
--   `SimpleGraph.DeleteFar`) has at least `δ n^r` cliques of size `r`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L149-L215
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L149-L215

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}

theorem TuranStability.CliqueRemoval.le_card_cliqueFinset_of_deleteFar (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.DeleteFar (fun H ↦ H.CliqueFree r) (ε * (card α ^ 2 : ℕ)) →
        δ * card α ^ r ≤ #(G.cliqueFinset r) := by sorry

alias «CliqueRemoval».«le_card_cliqueFinset_of_deleteFar» := TuranStability.CliqueRemoval.le_card_cliqueFinset_of_deleteFar
