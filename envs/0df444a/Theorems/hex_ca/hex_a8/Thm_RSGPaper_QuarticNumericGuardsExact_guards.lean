-- Prove2me | Theorems.hex_ca.hex_a8.Thm_RSGPaper_QuarticNumericGuardsExact_guards
-- name    : RSGPaper.QuarticNumericGuardsExact.guards
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:25:55.104193+00:00
-- url     : https://prove2.me/theorems/caa8ee02-15ce-59ae-83f8-30317ac66eec
-- title:
--   Exact ordered guard table for the quartic construction
-- statement:
--   Under the stated size bounds and well-formedness of the raw clauses, every channel and copy has the same ordered guard entries in the executable and typed constructions. Each numeric entry records the typed direction, linear row, and affine constant.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericGuardsExact.guards :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth s ≤ List.length fuel →
        2 ^ RSGPaper.QuarticChannelLayout.dataWidth s ≤ List.length fuel →
          2 ^ (s + 1) ≤ List.length fuel →
            0 < s →
              ∀ (data : List RSGPaper.QuarticNumericSAT.RawGuardClause),
                (∀ c ∈ data, RSGPaper.QuarticNumericClauseInput.ValidClause s c) →
                  RSGPaper.QuarticNumericStepScheduleExact.GuardAgreement fuel s data := by sorry
