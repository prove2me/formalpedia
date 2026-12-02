-- Prove2me | Theorems.hex_ba.hex_5c.Thm_TuranStability_clique_removal
-- name    : TuranStability.clique_removal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:09:54.067128+00:00
-- url     : https://prove2.me/theorems/ba5cab0e-c152-55c2-88a2-cd1ef7a0fed7
-- title:
--   Turan Stability: clique removal
-- statement:
--   **Clique removal lemma.** For every `r` and `ε > 0` there is `δ > 0` such that every finite
--   graph on `n` vertices with fewer than `δ n^r` cliques of size `r` has a `K_r`-free subgraph
--   obtained by deleting fewer than `ε n²` edges.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L127-L132
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L127-L132

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_84.hex_d3.Thm_TuranStability_CliqueRemoval_clique_removal

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability

theorem TuranStability.clique_removal (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], (#(G.cliqueFinset r) : ℝ) < δ * card α ^ r →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (card α ^ 2 : ℕ) ∧ G'.CliqueFree r := by sorry
