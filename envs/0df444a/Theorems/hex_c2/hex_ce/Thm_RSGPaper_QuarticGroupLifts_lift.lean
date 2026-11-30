-- Prove2me | Theorems.hex_c2.hex_ce.Thm_RSGPaper_QuarticGroupLifts_lift
-- name    : RSGPaper.QuarticGroupLifts.lift
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:30.445134+00:00
-- url     : https://prove2.me/theorems/c2ce98b7-f4f4-5e7a-862b-bb3357b1036e
-- title:
--   Position shifts in the witness group
-- statement:
--   A full color-compatible system in the colored Cayley graph generates a witness group with a lift of every position shift. The color geometry and comparison rows constrain the induced factors.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticGroupLifts.lift :
∀ {d r : RSGPaper.QuarticGraphSteps.Channel → ℕ} (R : RSGPaper.QuarticGraphColors.Rules d r),
  (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R)).Connected →
    (∀ (j : RSGPaper.QuarticGraphSteps.Channel), Submodule.span RSGPaper.QuarticGraphSteps.Bit (R.geometry j) = ⊤) →
      (∀ (j : RSGPaper.QuarticGraphSteps.Channel), (R.geometry j).Nonempty) →
        (∀ (j : RSGPaper.QuarticGraphSteps.Channel),
            Submodule.span RSGPaper.QuarticGraphSteps.Bit (RSGPaper.QuarticLabelAction.comparisonForms R j) = ⊤) →
          ∀
            (σ :
              RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R))
                  RSGPaper.IndexKind.full →
                ↥(RSGRecognition.GraphAut
                    (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R)))),
            RSGPaper.IsSystem (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R))
                RSGPaper.IndexKind.full σ →
              (∀
                  (i :
                    RSGPaper.IdxType (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R))
                      RSGPaper.IndexKind.full),
                  ↑(σ i) ∈ RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette R)) →
                ∀ (a : RSGPaper.QuarticGraphSteps.Positions d),
                  ∃ f,
                    RSGPaper.QuarticWitnessKernel.act a f ∈
                      RSGPaper.witnessGroup
                        (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R))
                        RSGPaper.IndexKind.full σ := by sorry
