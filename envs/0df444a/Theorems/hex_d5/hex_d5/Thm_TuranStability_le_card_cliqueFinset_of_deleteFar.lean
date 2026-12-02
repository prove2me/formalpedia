-- Prove2me | Theorems.hex_d5.hex_d5.Thm_TuranStability_le_card_cliqueFinset_of_deleteFar
-- name    : TuranStability.le_card_cliqueFinset_of_deleteFar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:08:56.876185+00:00
-- url     : https://prove2.me/theorems/d5d5e96b-8271-5386-8601-fd6e156eccab
-- title:
--   Turan Stability: le card clique Finset of delete Far
-- statement:
--   **Clique removal lemma, far form.** For every `r` and `ε > 0` there is `δ > 0` such that a
--   finite graph on `n` vertices that is `ε n²`-far from being `K_r`-free (in the sense of Mathlib's
--   `SimpleGraph.DeleteFar`) has at least `δ n^r` cliques of size `r`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L118-L122
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L118-L122

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_d8.hex_45.Thm_TuranStability_CliqueRemoval_le_card_cliqueFinset_of_deleteFar

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability

theorem TuranStability.le_card_cliqueFinset_of_deleteFar (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.DeleteFar (fun H ↦ H.CliqueFree r) (ε * (card α ^ 2 : ℕ)) →
        δ * card α ^ r ≤ #(G.cliqueFinset r) := by sorry
