-- Prove2me | Theorems.hex_65.hex_0f.Thm_RSGPaper_QuarticColoredEdgeKernel_derivative_zero
-- name    : RSGPaper.QuarticColoredEdgeKernel.derivative_zero
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:16:46.809522+00:00
-- url     : https://prove2.me/theorems/650f7370-ec24-5096-a6e3-6094381fa430
-- title:
--   Vanishing profile derivative for a colored edge stabilizer
-- statement:
--   Under the geometry and comparison spanning assumptions, the full color-compatible system and the indicated pure root witness force the profile derivative to vanish for the specified pure automorphisms that fix the associated edge.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Theorem 5.2 and Appendix A.5, https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticColoredEdgeKernel.derivative_zero :
∀ {d r : RSGPaper.QuarticGraphSteps.Channel → ℕ} (R : RSGPaper.QuarticGraphColors.Rules d r),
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
              ∀ (f : RSGPaper.QuarticRootAction.Profiles d r),
                RSGPaper.QuarticProfileKernel.pureAut f ∈
                    RSGPaper.witnessGroup
                      (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R))
                      RSGPaper.IndexKind.full σ →
                  ∀ (v : RSGPaper.QuarticGraphSteps.Vertex d r),
                    (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R)).Adj 0 v →
                      (RSGPaper.QuarticProfileKernel.pureAut f) 0 = 0 →
                        (RSGPaper.QuarticProfileKernel.pureAut f) v = v →
                          ∀ (i : RSGPaper.QuarticGraphSteps.Factor), (RSGPaper.delta (v.1 i)) (f i) = 0 := by sorry
