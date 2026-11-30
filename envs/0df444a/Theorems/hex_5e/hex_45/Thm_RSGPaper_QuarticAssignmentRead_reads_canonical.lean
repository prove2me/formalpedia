-- Prove2me | Theorems.hex_5e.hex_45.Thm_RSGPaper_QuarticAssignmentRead_reads_canonical
-- name    : RSGPaper.QuarticAssignmentRead.reads_canonical
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:29.124629+00:00
-- url     : https://prove2.me/theorems/5e452552-8040-5ace-9aed-8efb098effd3
-- title:
--   Recovering the planted SAT assignment
-- statement:
--   For the canonical quartic potential of one channel, the assignment read from the signed literal coefficients recovers the planted coefficient on every real slot.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticAssignmentRead.reads_canonical :
∀ {side : ℕ} (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit)
  (slot : RSGPaper.QuarticChannelLayout.Slot side) (negative : Bool),
  have x := RSGPaper.QuarticLiteralDirection.literal slot negative;
  RSGPaper.CubicGauge.scalar x (RSGPaper.CubicGauge.gradient (RSGPaper.QuarticSliceCoefficients.potential weight))
      (RSGPaper.QuarticClauseBit.excludeGroup (RSGPaper.QuarticLiteralDirection.group side) 0 x) =
    weight slot + if negative = Bool.true then 1 else 0 := by sorry
