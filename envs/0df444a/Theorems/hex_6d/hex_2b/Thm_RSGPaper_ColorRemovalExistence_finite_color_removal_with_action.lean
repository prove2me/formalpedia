-- Prove2me | Theorems.hex_6d.hex_2b.Thm_RSGPaper_ColorRemovalExistence_finite_color_removal_with_action
-- name    : RSGPaper.ColorRemovalExistence.finite_color_removal_with_action
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:16:46.354824+00:00
-- url     : https://prove2.me/theorems/6d2b3617-d842-5446-8263-7b6882c8f7ca
-- title:
--   Removing edge colors while preserving the group action
-- statement:
--   A finite connected graph with a partial undirected edge coloring and no isolated vertices admits the specified binary label enlargement. It is connected, and its full automorphism group is the direct product of the color-preserving automorphisms and the side actions. Bipartiteness of the base implies bipartiteness and primeness of the enlargement. Base color-preserving transitivity also gives transitivity of the enlargement.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Theorem 5.2 and Appendix A.5, https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.ColorRemovalExistence.finite_color_removal_with_action :
∀ {U : Type} [inst : Fintype U] {c : ℕ} (B : RSGPaper.ColorRemovalGraph.Palette U c) (n : ℕ),
  5 ≤ n →
    Fintype.card U ≤ 2 ^ n →
      c ≤ 2 ^ n →
        (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Connected →
          (∀ (u : U), ∃ v, (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Adj u v) →
            ∃ S : Fin c → Finset (RSGPaper.Pos (16 * n)),
              (RSGPaper.ColorRemovalGraph.graph B S).Connected ∧
                ((RSGPaper.ColorRemovalAutomorphisms.baseGraph B).IsBipartite →
                    (RSGPaper.ColorRemovalGraph.graph B S).IsBipartite ∧
                      RSGPaper.NoNontrivialModule (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                  (∃ e : RSGPaper.ColorRemovalAction.colored B × RSGPaper.ColorRemovalGroup.SideAction (16 * n) ≃* RSGRecognition.GraphAut (RSGPaper.ColorRemovalGraph.graph B S),
                      ∀ (p : ↥(RSGPaper.ColorRemovalAction.colored B) × RSGPaper.ColorRemovalGroup.SideAction (16 * n)),
                        (e p).val = p.2.on p.1.val) ∧
                    ((∀ (u v : U), ∃ π : RSGPaper.ColorRemovalAction.colored B, π.val u = v) →
                        RSGPaper.IsVertexTransitive (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                      ∀ (k : RSGPaper.IndexKind),
                        RSGPaper.HasSystem (RSGPaper.ColorRemovalGraph.graph B S) k ↔
                          ∃ σ,
                            RSGPaper.IsSystem (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k σ ∧
                              ∀ (a : RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k),
                                ↑(σ a) ∈ RSGPaper.ColorRemovalAction.colored B := by sorry
