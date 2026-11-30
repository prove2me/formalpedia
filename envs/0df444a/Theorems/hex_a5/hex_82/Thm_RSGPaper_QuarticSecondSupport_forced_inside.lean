-- Prove2me | Theorems.hex_a5.hex_82.Thm_RSGPaper_QuarticSecondSupport_forced_inside
-- name    : RSGPaper.QuarticSecondSupport.forced_inside
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:31.334064+00:00
-- url     : https://prove2.me/theorems/a582460a-d8ff-58c0-b040-c50475ca0bfb
-- title:
--   Support of the second normalized label profile
-- statement:
--   The primary guard rows force the second label component of a root-fixing profile into the specified field-gradient subspace with vanishing final coordinate.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticSecondSupport.forced_inside :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (j : RSGPaper.QuarticGraphSteps.Channel)
  (copy : Bool) (f : RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side),
  RSGPaper.QuarticGuardLaws.Holds clauses j copy f →
    f 0 = 0 →
      ∀ (x : RSGPaper.QuarticLiteralDirection.Position side),
        RSGPaper.QuarticNormalizeGuards.second f x ∈ RSGPaper.QuarticSecondSupport.allowed side := by sorry
