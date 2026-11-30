-- Prove2me | Theorems.hex_79.hex_aa.Thm_RSGPaper_QuarticGraphReduction_finite_graph
-- name    : RSGPaper.QuarticGraphReduction.finite_graph
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:16:46.956688+00:00
-- url     : https://prove2.me/theorems/79aaa68f-195b-5413-afce-32e1820205e8
-- title:
--   Uncolored finite graph realizing quartic clause data
-- statement:
--   Each quartic clause family of positive side with a literal in every clause yields a connected, vertex-transitive, prime bipartite graph. Its automorphism group is a 2-group of nilpotency class at most four and admits the specified binary chart with cubic profile bound. It has separate vertex and edge systems, and it has a full Riemannian system exactly when the quartic clause family is satisfiable.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Theorem 5.2 and Appendix A.5, https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticGraphReduction.finite_graph :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  0 < side →
    RSGPaper.QuarticCanonicalWitness.NonemptyClauses clauses →
      ∃ plants,
        have G := RSGPaper.ColorRemovalGraph.graph (RSGPaper.QuarticGraphReduction.basePalette clauses) plants;
        have C :=
          RSGPaper.QuarticUncoloredChart.extended (RSGPaper.QuarticGraphReduction.baseChart side)
            (RSGPaper.QuarticGraphReduction.labelDimension side);
        G.Connected ∧
          RSGPaper.IsVertexTransitive G ∧
            G.IsBipartite ∧
              (RSGRecognition.IsRSG G ↔ ∃ w, RSGPaper.QuarticSufficiency.Satisfies clauses w) ∧
                RSGPaper.NoNontrivialModule G ∧
                  IsPGroup 2 ↥(RSGRecognition.GraphAut G) ∧
                    Subgroup.upperCentralSeries (↥(RSGRecognition.GraphAut G)) 4 = ⊤ ∧
                      RSGPaper.HasSystem G RSGPaper.IndexKind.vertex ∧
                        RSGPaper.HasSystem G RSGPaper.IndexKind.edge ∧
                          ∀ g ∈ RSGRecognition.GraphAut G, RSGPaper.InChart C g := by sorry
