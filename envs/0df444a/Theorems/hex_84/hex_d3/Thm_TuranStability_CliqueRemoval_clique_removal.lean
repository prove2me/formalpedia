-- Prove2me | Theorems.hex_84.hex_d3.Thm_TuranStability_CliqueRemoval_clique_removal
-- name    : TuranStability.CliqueRemoval.clique_removal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:04:57.752069+00:00
-- url     : https://prove2.me/theorems/84d392f5-dbeb-5569-ae97-67c3f05ff980
-- title:
--   Clique Removal: clique removal
-- statement:
--   **Clique removal lemma.** For every `r` and `ε > 0` there is `δ > 0` such that every finite
--   graph on `n` vertices with fewer than `δ n^r` cliques of size `r` has a `K_r`-free subgraph
--   obtained by deleting fewer than `ε n²` edges.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L220-L230
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L220-L230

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

theorem TuranStability.CliqueRemoval.clique_removal (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], (#(G.cliqueFinset r) : ℝ) < δ * card α ^ r →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (card α ^ 2 : ℕ) ∧ G'.CliqueFree r := by sorry

alias «CliqueRemoval».«clique_removal» := TuranStability.CliqueRemoval.clique_removal
