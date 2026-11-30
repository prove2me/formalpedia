-- Prove2me | Theorems.hex_4f.hex_e9.Thm_RSGPaper_QuarticClauseOffset_score
-- name    : RSGPaper.QuarticClauseOffset.score
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:30.317441+00:00
-- url     : https://prove2.me/theorems/4fe9e703-afb9-5408-ba99-69559f7e05c8
-- title:
--   The signed literal score of a quartic offset
-- statement:
--   The pairing of the projected data offset with a selected literal is the variable value read from the normalized quartic potential, plus the sign bit of the literal. This identifies which clause offsets meet the contracted tensor orthogonality condition.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticClauseOffset.score :
∀ {side : ℕ} (p : RSGPaper.QuarticSliceRead.Potential side),
  RSGPaper.QuarticDataTensor.HomogeneousBound p →
    RSGPaper.QuarticFixedRows.Constrained p →
      (∀ (S : Finset (Fin (RSGPaper.QuarticChannelLayout.dataWidth side))),
          p S ≠ 0 → Set.InjOn (RSGPaper.QuarticLiteralDirection.group side) ↑S) →
        ∀ (slot : RSGPaper.QuarticChannelLayout.Slot side) (negative : Bool),
          RSGPaper.CubicGauge.dot (RSGPaper.QuarticLiteralDirection.literal slot negative)
              (RSGPaper.QuarticClauseOffset.offset p (RSGPaper.QuarticLiteralDirection.literal slot negative)) =
            RSGPaper.QuarticAssignmentRead.assignment p slot + if negative = Bool.true then 1 else 0 := by sorry
