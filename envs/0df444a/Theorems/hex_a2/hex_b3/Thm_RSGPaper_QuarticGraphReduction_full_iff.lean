-- Prove2me | Theorems.hex_a2.hex_b3.Thm_RSGPaper_QuarticGraphReduction_full_iff
-- name    : RSGPaper.QuarticGraphReduction.full_iff
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:50:33.618883+00:00
-- url     : https://prove2.me/theorems/a2b3ccdf-dc4e-58bc-ba0f-80ea5d11cccc
-- title:
--   Colored full systems characterize satisfiability
-- statement:
--   For positive side length, the base graph admits a full system whose maps preserve the palette exactly when the quartic clause list is satisfiable.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticGraphReduction.full_iff :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  0 < side →
    ((∃ (σ :
        RSGPaper.IdxType
            (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticGraphReduction.basePalette clauses))
            RSGPaper.IndexKind.full →
          ↥(RSGRecognition.GraphAut
              (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticGraphReduction.basePalette clauses)))),
        RSGPaper.IsSystem
            (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticGraphReduction.basePalette clauses))
            RSGPaper.IndexKind.full σ ∧
          ∀
            (i :
              RSGPaper.IdxType
                (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticGraphReduction.basePalette clauses))
                RSGPaper.IndexKind.full),
            ↑(σ i) ∈ RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticGraphReduction.basePalette clauses)) ↔
      ∃ (w :
        RSGPaper.QuarticGraphSteps.Channel → RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
        RSGPaper.QuarticSufficiency.Satisfies clauses w) := by sorry
