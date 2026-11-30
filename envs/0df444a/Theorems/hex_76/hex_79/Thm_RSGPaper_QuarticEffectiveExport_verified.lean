-- Prove2me | Theorems.hex_76.hex_79.Thm_RSGPaper_QuarticEffectiveExport_verified
-- name    : RSGPaper.QuarticEffectiveExport.verified
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:32:48.327893+00:00
-- url     : https://prove2.me/theorems/767977f2-fa87-53c0-b67d-f7d1ab56a585
-- title:
--   Graph promises for the effective fourth-root output
-- statement:
--   For valid quartic clause data and words of the stated lengths, the graph enumerated by the effective construction has the graph, chart, and automorphism-group promises of Theorem 5.2. Its Riemannian symmetry is equivalent to satisfiability of the quartic clause data.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticEffectiveExport.verified :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (labels fuel : RSGRecognition.Word),
  List.length labels = 2 ^ RSGPaper.QuarticGraphReduction.labelDimension side →
    ∀ (width : List.length fuel = RSGPaper.QuarticEffectiveExport.TableWidth side),
      0 < side →
        RSGPaper.QuarticCanonicalWitness.NonemptyClauses clauses →
          have G := RSGPaper.QuarticEffectiveExport.numbered clauses labels;
          have C := RSGPaper.QuarticEffectiveExport.numberedChart side;
          have gs := RSGPaper.QuarticEffectiveExport.numberedGenerators clauses fuel width;
          G.Connected ∧
            RSGPaper.IsVertexTransitive G ∧
              G.IsBipartite ∧
                RSGPaper.NoNontrivialModule G ∧
                  IsPGroup 2 ↥(RSGRecognition.GraphAut G) ∧
                    Subgroup.upperCentralSeries (↥(RSGRecognition.GraphAut G)) 4 = ⊤ ∧
                      RSGPaper.HasSystem G RSGPaper.IndexKind.vertex ∧
                        RSGPaper.HasSystem G RSGPaper.IndexKind.edge ∧
                          (∀ g ∈ RSGRecognition.GraphAut G, RSGPaper.InChart C g) ∧
                            Subgroup.closure
                                  {g : Equiv.Perm (Fin (RSGPaper.QuarticEffectiveExport.vertexCount side)) | g ∈ gs} =
                                RSGRecognition.GraphAut G ∧
                              (RSGRecognition.IsRSG G ↔
                                ∃ (w :
                                  RSGPaper.QuarticGraphSteps.Channel →
                                    RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
                                  RSGPaper.QuarticSufficiency.Satisfies clauses w) := by sorry
