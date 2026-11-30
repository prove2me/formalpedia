-- Prove2me | Theorems.hex_9e.hex_81.Thm_RSGPaper_QuarticLocalStabilizer_clause_epsilon
-- name    : RSGPaper.QuarticLocalStabilizer.clause_epsilon
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:16:47.068533+00:00
-- url     : https://prove2.me/theorems/9e812f8f-5aab-5a0e-a8af-13b517f57eec
-- title:
--   Vanishing second quadratic coefficient at a true literal
-- statement:
--   For the displayed local residual profile and a true signed literal, vanishing of the specified derivative at the corresponding direction and the root forces the remaining binary coefficient to vanish.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Theorem 5.2 and Appendix A.5, https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticLocalStabilizer.clause_epsilon :
∀ {side : ℕ} (w : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit)
  (ε : RSGPaper.BooleanMonomials.Bit) (slot : RSGPaper.QuarticChannelLayout.Slot side) (negative : Bool)
  (c : RSGPaper.QuarticLiteralDirection.Position side)
  (h : RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side),
  RSGPaper.QuarticLocalStabilizer.Residual h →
    (w slot + if negative = Bool.true then 1 else 0) = 1 →
      RSGPaper.QuarticJointGuards.delta
            (RSGPaper.QuarticLiteralDirection.a (RSGPaper.QuarticLiteralDirection.literal slot negative))
            (RSGPaper.QuarticLocalStabilizer.expression w ε c h) 0 =
          0 →
        ε = 0 := by sorry
