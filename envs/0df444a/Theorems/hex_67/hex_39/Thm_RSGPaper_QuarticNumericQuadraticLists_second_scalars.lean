-- Prove2me | Theorems.hex_67.hex_39.Thm_RSGPaper_QuarticNumericQuadraticLists_second_scalars
-- name    : RSGPaper.QuarticNumericQuadraticLists.second_scalars
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:27:34.142457+00:00
-- url     : https://prove2.me/theorems/67394c62-b372-5180-8e7d-021bee3a7c53
-- title:
--   Ordered second scalar guard rows
-- statement:
--   Given the specified binary profile and enough table and label storage, the numeric second scalar guard list encodes the typed list for any clause list, channel, and copy.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericQuadraticLists.second_scalars :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth s ≤ List.length fuel →
        ∀ (cs : List (RSGPaper.QuarticGuardTable.Clause s)) (j : RSGPaper.QuarticGraphSteps.Channel) (copy : Bool)
          (second : RSGPaper.QuarticLiteralDirection.Position s → RSGPaper.QuarticLiteralDirection.Position s)
          (agrees : second = RSGPaper.QuarticNativeSecond.profile (RSGPaper.QuarticChannelLayout.dataWidth s)),
          List.Forall₂ RSGPaper.QuarticNumericLocalForms.EncodesEntry
            (RSGPaper.QuarticNumericGuards.secondScalars (RSGPaper.QuarticNumericDirections.config fuel s))
            (RSGPaper.QuarticGuardQuadraticEntries.secondScalar cs j copy second agrees) := by sorry
