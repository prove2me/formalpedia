-- Prove2me | Theorems.hex_88.hex_8a.Thm_RSGPaper_QuarticEffectiveGraph_structure_of_graph
-- name    : RSGPaper.QuarticEffectiveGraph.structure_of_graph
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:45:01.955732+00:00
-- url     : https://prove2.me/theorems/888a4088-52d9-558c-aef0-9e63e990770f
-- title:
--   Full promises of the effective graph
-- statement:
--   For positive side length and nonempty clause data, a label word of the required length yields a graph with the connectivity, bipartiteness, vertex transitivity, module, group, chart, and system guarantees of Theorem 5.2. Its Riemannian symmetry is equivalent to satisfiability of the clause data.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticEffectiveGraph.structure_of_graph :
∀ {side : ℕ} (fuel : RSGRecognition.Word) (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  List.length fuel = 2 ^ RSGPaper.QuarticGraphReduction.labelDimension side →
    0 < side →
      RSGPaper.QuarticCanonicalWitness.NonemptyClauses clauses →
        have G := RSGPaper.QuarticEffectiveGraph.graph fuel clauses;
        G.Connected ∧
          RSGPaper.IsVertexTransitive G ∧
            G.IsBipartite ∧
              RSGPaper.NoNontrivialModule G ∧
                IsPGroup 2 ↥(RSGRecognition.GraphAut G) ∧
                  Subgroup.upperCentralSeries (↥(RSGRecognition.GraphAut G)) 4 = ⊤ ∧
                    RSGPaper.HasSystem G RSGPaper.IndexKind.vertex ∧
                      RSGPaper.HasSystem G RSGPaper.IndexKind.edge ∧
                        (∀ g ∈ RSGRecognition.GraphAut G,
                            RSGPaper.InChart (RSGPaper.QuarticEffectiveGraph.chart side) g) ∧
                          (RSGRecognition.IsRSG G ↔
                            ∃ (w :
                              RSGPaper.QuarticGraphSteps.Channel →
                                RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
                              RSGPaper.QuarticSufficiency.Satisfies clauses w) := by sorry
