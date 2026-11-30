-- Prove2me | Theorems.hex_81.hex_40.Thm_RSGPaper_QuarticEffectiveExport_generates
-- name    : RSGPaper.QuarticEffectiveExport.generates
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:43:24.606709+00:00
-- url     : https://prove2.me/theorems/8140f5a8-9b4d-5046-87e3-7e255cf0f5a4
-- title:
--   Generators of the effective uncolored graph
-- statement:
--   For label and fuel words of the required lengths, the closure of the emitted list is the entire automorphism group of the effective uncolored graph.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticEffectiveExport.generates :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (labels fuel : RSGRecognition.Word),
  List.length labels = 2 ^ RSGPaper.QuarticGraphReduction.labelDimension side →
    ∀ (width : List.length fuel = RSGPaper.QuarticEffectiveExport.TableWidth side),
      Subgroup.closure
          {g : Equiv.Perm (RSGPaper.QuarticEffectiveExport.U side) |
            g ∈ RSGPaper.QuarticEffectiveExport.generators clauses fuel width} =
        RSGRecognition.GraphAut (RSGPaper.QuarticEffectiveGraph.graph labels clauses) := by sorry
