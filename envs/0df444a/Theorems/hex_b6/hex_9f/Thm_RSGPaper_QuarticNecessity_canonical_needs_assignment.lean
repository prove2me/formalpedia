-- Prove2me | Theorems.hex_b6.hex_9f.Thm_RSGPaper_QuarticNecessity_canonical_needs_assignment
-- name    : RSGPaper.QuarticNecessity.canonical_needs_assignment
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:16:46.986264+00:00
-- url     : https://prove2.me/theorems/b69fb7b6-66fb-59bb-8477-321fa9a4db96
-- title:
--   A colored Riemannian system gives a satisfying assignment
-- statement:
--   For positive side, a full system on the canonical quartic graph whose witnesses all preserve the colors yields a binary assignment satisfying the clause constraints on the two channels.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Theorem 5.2 and Appendix A.5, https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticNecessity.canonical_needs_assignment :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  0 < side →
    ∀
      (σ :
        RSGPaper.IdxType
            (RSGPaper.ColorRemovalAutomorphisms.baseGraph
              (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses)))
            RSGPaper.IndexKind.full →
          ↥(RSGRecognition.GraphAut
              (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses))))),
      RSGPaper.IsSystem
          (RSGPaper.ColorRemovalAutomorphisms.baseGraph
            (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses)))
          RSGPaper.IndexKind.full σ →
        (∀
            (i :
              RSGPaper.IdxType
                (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                  (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses)))
                RSGPaper.IndexKind.full),
            ↑(σ i) ∈
              RSGPaper.ColorRemovalAction.colored
                (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses))) →
          ∃ w, RSGPaper.QuarticSufficiency.Satisfies clauses w := by sorry
