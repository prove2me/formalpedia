-- Prove2me | Theorems.hex_60.hex_62.Thm_RSGPaper_QuarticNumericGuardsExact_matched_guards
-- name    : RSGPaper.QuarticNumericGuardsExact.matched_guards
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:59:45.151172+00:00
-- url     : https://prove2.me/theorems/6062d2d5-1ac2-5a92-bf86-2f6cd7c973fd
-- title:
--   Entrywise agreement of the individual guard lists
-- statement:
--   For valid raw clauses, positive side length, and sufficient storage, the executable guard lists agree with each corresponding typed list, in the original list order, for every channel and copy.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericGuardsExact.matched_guards :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth s ≤ List.length fuel →
        2 ^ RSGPaper.QuarticChannelLayout.dataWidth s ≤ List.length fuel →
          2 ^ (s + 1) ≤ List.length fuel →
            0 < s →
              ∀ (data : List RSGPaper.QuarticNumericSAT.RawGuardClause),
                (∀ c ∈ data, RSGPaper.QuarticNumericClauseInput.ValidClause s c) →
                  (∀ (j : RSGPaper.QuarticGraphSteps.Channel) (copy : Bool),
                      List.Forall₂ RSGPaper.QuarticNumericLocalForms.EncodesEntry
                        (RSGPaper.QuarticNumericGuards.firstUnits (RSGPaper.QuarticNumericDirections.config fuel s))
                        (RSGPaper.QuarticGuardQuadraticEntries.firstUnit
                          (List.map (RSGPaper.QuarticNumericSATCorrect.decode s) data) j copy)) →
                    (∀ (j : RSGPaper.QuarticGraphSteps.Channel) (copy : Bool),
                        List.Forall₂ RSGPaper.QuarticNumericLocalForms.EncodesEntry
                          (RSGPaper.QuarticNumericGuards.secondUnits (RSGPaper.QuarticNumericDirections.config fuel s))
                          (RSGPaper.QuarticGuardQuadraticEntries.secondUnit
                            (List.map (RSGPaper.QuarticNumericSATCorrect.decode s) data) j copy)) →
                      RSGPaper.QuarticNumericStepScheduleExact.GuardAgreement fuel s data := by sorry
