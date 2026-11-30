-- Prove2me | Theorems.hex_5c.hex_7a.Thm_RSGPaper_ColorRemovalCompatible_has_system_iff
-- name    : RSGPaper.ColorRemovalCompatible.has_system_iff
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:11:58.140011+00:00
-- url     : https://prove2.me/theorems/5c7a5dfa-6895-50ef-b7df-4872b01be936
-- title:
--   Systems under color removal
-- statement:
--   For a connected palette graph with no isolated vertices, the stated size, distinct-cardinality, and rigidity assumptions on the label sets give an equivalence between systems on the expanded graph and compatible systems on the base graph, for each index kind and nonzero offset.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.ColorRemovalCompatible.has_system_iff :
∀ {U : Type} {c t : ℕ} [inst : Fintype U] (B : RSGPaper.ColorRemovalGraph.Palette U c)
  (S : Fin c → Finset (RSGPaper.Pos t)) (M : ℕ),
  (∀ (i : Fin c), (S i).card ≤ M) →
    2 * Fintype.card U * M < Fintype.card (RSGPaper.Pos t) →
      (∀ (i : Fin c), 0 ∈ S i) →
        (Function.Injective fun (i : Fin c) => (S i).card) →
          (∀ (i : Fin c), RSGPaper.ColorRemovalRigidity.IsolatedDirections (S i)) →
            (∀ (i : Fin c) (a : RSGPaper.Pos t), (∀ (x : RSGPaper.Pos t), x + a ∈ S i ↔ x ∈ S i) → a = 0) →
              (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Connected →
                (∀ (u : U), ∃ (v : U), (RSGPaper.ColorRemovalAutomorphisms.baseGraph B).Adj u v) →
                  ∀ (offset : RSGPaper.Pos t),
                    offset ≠ 0 →
                      ∀ (k : RSGPaper.IndexKind),
                        RSGPaper.HasSystem (RSGPaper.ColorRemovalGraph.graph B S) k ↔
                          ∃ (σ :
                            RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k →
                              ↥(RSGRecognition.GraphAut (RSGPaper.ColorRemovalAutomorphisms.baseGraph B))),
                            RSGPaper.IsSystem (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k σ ∧
                              ∀ (a : RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph B) k),
                                ↑(σ a) ∈ RSGPaper.ColorRemovalAction.colored B := by sorry
