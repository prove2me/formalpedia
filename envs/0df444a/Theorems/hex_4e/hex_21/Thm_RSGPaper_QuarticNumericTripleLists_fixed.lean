-- Prove2me | Theorems.hex_4e.hex_21.Thm_RSGPaper_QuarticNumericTripleLists_fixed
-- name    : RSGPaper.QuarticNumericTripleLists.fixed
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:27:34.145426+00:00
-- url     : https://prove2.me/theorems/4e21051f-40cb-59d6-8d30-fbaf2c177e40
-- title:
--   Ordered list of fixed triple guards
-- statement:
--   With sufficient field and label storage, the executable fixed-triple list encodes the typed fixed guard list in the given channel and copy, in order.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericTripleLists.fixed :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    2 ^ (s + 1) ≤ List.length fuel →
      RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
        ∀ (cs : List (RSGPaper.QuarticGuardTable.Clause s)) (j : RSGPaper.QuarticGraphSteps.Channel) (copy : Bool),
          List.Forall₂ RSGPaper.QuarticNumericLocalForms.EncodesEntry
            (RSGPaper.QuarticNumericGuards.triples
              (RSGPaper.QuarticNumericDirections.config fuel s, RSGPaper.QuarticNumericModel.prepared (fuel, s)))
            (RSGPaper.QuarticGuardDataEntries.fixed cs j copy RSGPaper.QuarticEffectiveModel.triple
              (RSGPaper.QuarticEffectiveModel.triple_correct s)) := by sorry
