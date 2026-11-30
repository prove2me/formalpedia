-- Prove2me | Theorems.hex_7e.hex_7d.Thm_RSGPaper_QuarticNumericClauseStep_direction_exact_from_clause
-- name    : RSGPaper.QuarticNumericClauseStep.direction_exact_from_clause
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:25:54.96171+00:00
-- url     : https://prove2.me/theorems/7e7d7f9a-563c-53f4-ba87-3118092f8e8e
-- title:
--   Direction for a single clause and channel
-- statement:
--   With the required storage and an admissible raw clause, the numeric direction word in a channel is the binary code of that channel's typed clause direction.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericClauseStep.direction_exact_from_clause :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericStepPositions.PositionFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      0 < s →
        ∀ (c : RSGPaper.QuarticNumericSAT.RawGuardClause),
          RSGPaper.QuarticNumericClauseInput.ValidClause s c →
            ∀ (j : RSGPaper.QuarticGraphSteps.Channel),
              RSGPaper.QuarticNumericDirections.direction (RSGPaper.QuarticNumericDirections.config fuel s)
                  (RSGPaper.QuarticNumericGuards.channelInput (RSGPaper.QuarticNumericDirections.config fuel s) (↑j)
                      c).2 =
                RSGPaper.ChartNumericInput.vectorCode
                  (RSGPaper.QuarticGuardTable.clauseDirections (RSGPaper.QuarticNumericSATCorrect.decode s c) j) := by sorry
