-- Prove2me | Theorems.hex_9f.hex_2b.Thm_RSGPaper_ColorRemovalWordPlan_numeric_color_removal
-- name    : RSGPaper.ColorRemovalWordPlan.numeric_color_removal
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:11:58.448789+00:00
-- url     : https://prove2.me/theorems/9f2b32f3-c6a9-5bf0-a28b-d4aca01959ba
-- title:
--   Effective color removal from a binary table
-- statement:
--   A fuel word of length $2^{16n}$ supplies the color-removal label sets for a connected palette graph with at most $2^n$ vertices and colors, where $n$ is at least five. These labels meet the hypotheses needed for the graph, action, and system guarantees.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.ColorRemovalWordPlan.numeric_color_removal :
∀ {U : Type} {c : ℕ} [inst : Fintype U] (B : RSGPaper.ColorRemovalGraph.Palette U c) (fuel : RSGRecognition.Word)
  (n : ℕ),
  5 ≤ n →
    Fintype.card U ≤ 2 ^ n →
      c ≤ 2 ^ n →
        List.length fuel = 2 ^ (16 * n) →
          (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Connected →
            (∀ (u : U), ∃ (v : U), (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Adj u v) →
              have S := RSGPaper.ColorRemovalWordPlan.plants fuel (16 * n) c;
              (RSGPaper.ColorRemovalGraph.graph B S).Connected ∧
                ((RSGPaper.ColorRemovalAutomorphisms.baseGraph B).IsBipartite →
                    (RSGPaper.ColorRemovalGraph.graph B S).IsBipartite ∧
                      RSGPaper.NoNontrivialModule (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                  (∃ (e :
                      ↥(RSGPaper.ColorRemovalAction.colored B) × RSGPaper.ColorRemovalGroup.SideAction (16 * n) ≃*
                        ↥(RSGRecognition.GraphAut (RSGPaper.ColorRemovalGraph.graph B S))),
                      ∀ (p : ↥(RSGPaper.ColorRemovalAction.colored B) × RSGPaper.ColorRemovalGroup.SideAction (16 * n)),
                        (e p).val = p.2.on p.1.val) ∧
                    ((∀ (u v : U), ∃ (π : ↥(RSGPaper.ColorRemovalAction.colored B)), π.val u = v) →
                        RSGPaper.IsVertexTransitive (RSGPaper.ColorRemovalGraph.graph B S)) ∧
                      ∀ (k : RSGPaper.IndexKind),
                        RSGPaper.HasSystem (RSGPaper.ColorRemovalGraph.graph B S) k ↔
                          ∃ (σ :
                            RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k →
                              ↥(RSGRecognition.GraphAut (RSGPaper.ColorRemovalAutomorphisms.baseGraph B))),
                            RSGPaper.IsSystem (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k σ ∧
                              ∀ (a : RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k),
                                ↑(σ a) ∈ RSGPaper.ColorRemovalAction.colored B := by sorry
