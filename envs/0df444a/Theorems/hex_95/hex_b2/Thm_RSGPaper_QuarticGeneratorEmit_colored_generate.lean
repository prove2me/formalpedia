-- Prove2me | Theorems.hex_95.hex_b2.Thm_RSGPaper_QuarticGeneratorEmit_colored_generate
-- name    : RSGPaper.QuarticGeneratorEmit.colored_generate
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:18:00.621594+00:00
-- url     : https://prove2.me/theorems/95b207ca-0be1-5dc6-b1a0-7addc605b479
-- title:
--   Enumeration of colored generators
-- statement:
--   For a table enumerating the addresses and an exact ordered list of valid steps, the span and nonemptiness hypotheses on the geometry and comparison forms ensure that the emitted colored generators generate the full color-preserving subgroup.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticGeneratorEmit.colored_generate :
∀ {d r : ℕ} (fuel : RSGRecognition.Word)
  (E :
    (RSGPaper.QuarticProfileMatrix.Address (fun (x : RSGPaper.QuarticGraphSteps.Channel) => d)
        fun (x : RSGPaper.QuarticGraphSteps.Channel) => r) ≃
      Fin (List.length fuel))
  (R :
    RSGPaper.QuarticGraphColors.Rules (fun (x : RSGPaper.QuarticGraphSteps.Channel) => d)
      fun (x : RSGPaper.QuarticGraphSteps.Channel) => r)
  (steps : List (RSGPaper.QuarticGraphColors.Step fun (x : RSGPaper.QuarticGraphSteps.Channel) => d)),
  (∀ (s : RSGPaper.QuarticGraphColors.Step fun (x : RSGPaper.QuarticGraphSteps.Channel) => d),
      s ∈ steps ↔ RSGPaper.QuarticGraphColors.Valid R s) →
    (∀ (j : RSGPaper.QuarticGraphSteps.Channel), Submodule.span RSGPaper.QuarticGraphSteps.Bit (R.geometry j) = ⊤) →
      (∀ (j : RSGPaper.QuarticGraphSteps.Channel), (R.geometry j).Nonempty) →
        (∀ (j : RSGPaper.QuarticGraphSteps.Channel),
            Submodule.span RSGPaper.QuarticGraphSteps.Bit (RSGPaper.QuarticLabelAction.comparisonForms R j) = ⊤) →
          Subgroup.closure
              {g :
                Equiv.Perm
                  (RSGPaper.QuarticGraphSteps.Vertex (fun (x : RSGPaper.QuarticGraphSteps.Channel) => d)
                    fun (x : RSGPaper.QuarticGraphSteps.Channel) => r) |
                g ∈ RSGPaper.QuarticGeneratorEmit.coloredGenerators fuel E R steps} =
            RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette R) := by sorry
