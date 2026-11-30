-- Prove2me | Theorems.hex_6a.hex_1a.Thm_RSGPaper_QuarticGenerators_generates_colored
-- name    : RSGPaper.QuarticGenerators.generates_colored
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:34:51.043606+00:00
-- url     : https://prove2.me/theorems/6a1a5cf2-845f-50f3-9ad1-c5d2202faabd
-- title:
--   Generation from spans of positions and profiles
-- statement:
--   For the stated spanning geometry and comparison forms, lists spanning the position and profile spaces give a set of generators for the full color-preserving action.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticGenerators.generates_colored :
∀ {d r : RSGPaper.QuarticGraphSteps.Channel → ℕ} (R : RSGPaper.QuarticGraphColors.Rules d r),
  (∀ (j : RSGPaper.QuarticGraphSteps.Channel), Submodule.span RSGPaper.QuarticGraphSteps.Bit (R.geometry j) = ⊤) →
    (∀ (j : RSGPaper.QuarticGraphSteps.Channel), (R.geometry j).Nonempty) →
      (∀ (j : RSGPaper.QuarticGraphSteps.Channel),
          Submodule.span RSGPaper.QuarticGraphSteps.Bit (RSGPaper.QuarticLabelAction.comparisonForms R j) = ⊤) →
        ∀ (steps : List (RSGPaper.QuarticGraphSteps.Positions d))
          (profiles : List (RSGPaper.QuarticRootAction.Profiles d r)),
          Submodule.span RSGPaper.QuarticGraphSteps.Bit {a : RSGPaper.QuarticGraphSteps.Positions d | a ∈ steps} = ⊤ →
            Submodule.span RSGPaper.QuarticGraphSteps.Bit {f : RSGPaper.QuarticRootAction.Profiles d r | f ∈ profiles} =
                RSGPaper.QuarticProfileKernel.kernel R →
              Subgroup.closure
                  {g : Equiv.Perm (RSGPaper.QuarticGraphSteps.Vertex d r) |
                    g ∈ RSGPaper.QuarticGenerators.generators steps profiles} =
                RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette R) := by sorry
