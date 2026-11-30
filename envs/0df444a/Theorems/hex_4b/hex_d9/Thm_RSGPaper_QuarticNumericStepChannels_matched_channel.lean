-- Prove2me | Theorems.hex_4b.hex_d9.Thm_RSGPaper_QuarticNumericStepChannels_matched_channel
-- name    : RSGPaper.QuarticNumericStepChannels.matched_channel
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:01:08.675208+00:00
-- url     : https://prove2.me/theorems/4bd9e6e8-c1de-574f-807d-9ea2159b576e
-- title:
--   Exact executable schedule for a single channel
-- statement:
--   For the specified coordinate and table storage and compatibility of the rule table, the numerical step list in one channel encodes the corresponding typed list in order.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericStepChannels.matched_channel :
∀ (x : RSGPaper.QuarticNumericDirections.Config) (m : RSGPaper.QuarticNumericModel.Model)
  (data : List RSGPaper.QuarticNumericSAT.RawGuardClause)
  (R :
    RSGPaper.QuarticGraphColors.Rules
      (fun (x_1 : RSGPaper.QuarticGraphSteps.Channel) => RSGPaper.QuarticCanonicalProfiles.posWidth x.2.1)
      fun (x_1 : RSGPaper.QuarticGraphSteps.Channel) => RSGPaper.QuarticCanonicalProfiles.labWidth x.2.1),
  RSGPaper.QuarticNumericStepPositions.PositionFits x →
    RSGPaper.QuarticNumericGlobalForms.LabelSpaceFits x →
      RSGPaper.QuarticNumericLocalForms.LabFits x →
        2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth x.2.1 ≤ List.length x.1 →
          (R.high = fun (x_1 : RSGPaper.QuarticGraphSteps.Channel) =>
              RSGPaper.QuarticPrimaryLayout.high (RSGPaper.QuarticChannelLayout.layout x.2.1)) →
            (R.comparisonRows = fun (x_1 : RSGPaper.QuarticGraphSteps.Channel) =>
                RSGPaper.QuarticPrimaryLayout.comparisonRows (RSGPaper.QuarticChannelLayout.layout x.2.1)) →
              ∀ (dirs : RSGPaper.QuarticEffectiveSteps.ClauseDirections x.2.1)
                (cs : List (RSGPaper.QuarticGuardTable.Clause x.2.1)) (j : RSGPaper.QuarticGraphSteps.Channel),
                (∀ (a : RSGPaper.Pos (RSGPaper.QuarticCanonicalProfiles.posWidth x.2.1)) (copy : Bool),
                    List.Forall₂ (RSGPaper.QuarticNumericKernelCorrect.Mask (RSGPaper.QuarticNumericGlobalForms.base x))
                      (RSGPaper.QuarticNumericSteps.guardRows x
                        (RSGPaper.QuarticNumericProfile.factorCode (RSGPaper.QuarticGraphSteps.primary j copy))
                        (RSGPaper.ChartNumericInput.vectorCode a)
                        (RSGPaper.QuarticNumericGuards.allEntries ((x, m), ↑j, data) copy))
                      (RSGPaper.QuarticProfileKernel.rowMaps R (RSGPaper.QuarticGraphColors.Step.guard j copy a))) →
                  List.Forall₂
                    (RSGPaper.QuarticNumericKernelCorrect.StepMask (RSGPaper.QuarticNumericGlobalForms.base x) R)
                    (RSGPaper.QuarticNumericStepChannels.channelCandidates x dirs cs j)
                    (RSGPaper.QuarticNumericSteps.channelSteps ((x, m), data) ↑j) := by sorry
