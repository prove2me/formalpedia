-- Prove2me | Theorems.hex_8c.hex_75.Thm_RSGPaper_QuarticEffectiveExport_base_generates
-- name    : RSGPaper.QuarticEffectiveExport.base_generates
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:43:24.560221+00:00
-- url     : https://prove2.me/theorems/8c75ca09-2c0a-5652-a866-6fd40b4b0a57
-- title:
--   Generators of the effective colored graph
-- statement:
--   When the fuel word has the prescribed width for the input side length, the emitted base generator list generates the full color-preserving automorphism subgroup of the effective palette.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticEffectiveExport.base_generates :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (fuel : RSGRecognition.Word)
  (width : List.length fuel = RSGPaper.QuarticEffectiveExport.TableWidth side),
  Subgroup.closure
      {g : Equiv.Perm (RSGPaper.QuarticCompiledPalette.VertexAt side) |
        g ∈ RSGPaper.QuarticEffectiveExport.baseGenerators clauses fuel width} =
    RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticEffectiveGraph.palette clauses) := by sorry
