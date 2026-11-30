-- Prove2me | Theorems.hex_98.hex_dd.Thm_RSGPaper_QuarticCanonicalGuards_requested
-- name    : RSGPaper.QuarticCanonicalGuards.requested
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:42:04.248081+00:00
-- url     : https://prove2.me/theorems/98dde5cf-95a7-59ad-80c0-b739053f3764
-- title:
--   The canonical native profile satisfies each requested row
-- statement:
--   For an assignment and any guard request at a given channel, copy, and direction, the row evaluates on the canonical native derivative to its specified affine bit.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticCanonicalGuards.requested :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (channel : RSGPaper.QuarticGraphSteps.Channel)
  (copy : Bool) (w : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit)
  (dir x : RSGPaper.QuarticLiteralDirection.Position side) (r : RSGPaper.QuarticGuardTable.NativeRow side),
  RSGPaper.QuarticGuardTable.Request clauses channel copy dir r →
    r.1 (RSGPaper.QuarticJointGuards.delta dir (RSGPaper.QuarticCanonicalProfiles.native w) x) = r.2 := by sorry
