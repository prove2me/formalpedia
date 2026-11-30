-- Prove2me | Theorems.hex_98.hex_a0.Thm_RSGPaper_QuarticCanonicalWitness_vertex_witness
-- name    : RSGPaper.QuarticCanonicalWitness.vertex_witness
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:16:46.87213+00:00
-- url     : https://prove2.me/theorems/98a0f420-39ed-5dfa-9bc7-21ad786df612
-- title:
--   Canonical root witness of the colored quartic graph
-- statement:
--   When each clause has a literal, every canonical system profile defines a color-preserving involution that fixes the root and moves all its neighbors.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Theorem 5.2 and Appendix A.5, https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticCanonicalWitness.vertex_witness :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  RSGPaper.QuarticCanonicalWitness.NonemptyClauses clauses →
    ∀
      (w :
        RSGPaper.QuarticGraphSteps.Channel → RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
      have R := RSGPaper.QuarticGuardTable.rules clauses;
      ∃ g : RSGRecognition.GraphAut (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R)),
        ↑g = RSGPaper.QuarticProfileKernel.pureAut (RSGPaper.QuarticCanonicalProfiles.systemProfile w) ∧
          ↑g ∈ RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette R) ∧
            RSGRecognition.ValidAt (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R))
              (Sum.inl 0) g := by sorry
