-- Prove2me | Theorems.hex_58.hex_56.Thm_RSGPaper_QuarticNumericStepScheduleExact_scheduled
-- name    : RSGPaper.QuarticNumericStepScheduleExact.scheduled
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:01:08.508837+00:00
-- url     : https://prove2.me/theorems/5856b112-6f04-52da-9422-a69d650fdfe9
-- title:
--   Exact ordered step schedule of the quartic construction
-- statement:
--   Under the stated storage bounds and well-formedness of the raw clauses, agreement of the ordered guard entries yields agreement of the entire executable step schedule with the typed construction. This includes every channel, both binary steps, and the clause steps.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericStepScheduleExact.scheduled :
∀ (fuel : RSGRecognition.Word) (s : ℕ) (data : List RSGPaper.QuarticNumericSAT.RawGuardClause),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth s ≤ List.length fuel →
      RSGPaper.QuarticNumericStepPositions.PositionFits (RSGPaper.QuarticNumericDirections.config fuel s) →
        RSGPaper.QuarticNumericGlobalForms.LabelSpaceFits (RSGPaper.QuarticNumericDirections.config fuel s) →
          RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
            0 < s →
              (∀ c ∈ data, RSGPaper.QuarticNumericClauseInput.ValidClause s c) →
                RSGPaper.QuarticNumericStepScheduleExact.GuardAgreement fuel s data →
                  let x := RSGPaper.QuarticNumericDirections.config fuel s;
                  have cs := List.map (RSGPaper.QuarticNumericSATCorrect.decode s) data;
                  have o := RSGPaper.QuarticEffectiveGraph.operations s;
                  List.Forall₂
                    (RSGPaper.QuarticNumericKernelCorrect.StepMask (RSGPaper.QuarticNumericGlobalForms.base x)
                      (RSGPaper.QuarticCompiledPalette.rules o cs))
                    (RSGPaper.QuarticEffectiveSteps.validSteps (RSGPaper.QuarticCompiledPalette.directions o) cs)
                    (RSGPaper.QuarticNumericSteps.steps ((x, RSGPaper.QuarticNumericModel.prepared (fuel, s)), data)) := by sorry
