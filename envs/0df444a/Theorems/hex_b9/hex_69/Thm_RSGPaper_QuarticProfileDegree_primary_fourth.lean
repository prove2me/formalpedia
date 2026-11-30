-- Prove2me | Theorems.hex_b9.hex_69.Thm_RSGPaper_QuarticProfileDegree_primary_fourth
-- name    : RSGPaper.QuarticProfileDegree.primary_fourth
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:29.371322+00:00
-- url     : https://prove2.me/theorems/b9699748-5c8f-551f-afa3-72bf758050e2
-- title:
--   Fourth differences of a primary automorphism profile
-- statement:
--   For a color-preserving automorphism of the canonical quartic graph, the fourth finite difference of each primary-factor profile vanishes.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticProfileDegree.primary_fourth :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side))
  (f :
    RSGPaper.QuarticRootAction.Profiles (fun x => RSGPaper.QuarticCanonicalProfiles.posWidth side) fun x =>
      RSGPaper.QuarticCanonicalProfiles.labWidth side),
  RSGPaper.QuarticProfileKernel.pureAut f ∈
      RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses)) →
    ∀ (j : RSGPaper.QuarticGraphSteps.Channel) (copy : Bool)
      (a b c d : RSGPaper.Pos (RSGPaper.QuarticCanonicalProfiles.posWidth side)),
      (RSGPaper.delta a)
          ((RSGPaper.delta b)
            ((RSGPaper.delta c) ((RSGPaper.delta d) (f (RSGPaper.QuarticGraphSteps.primary j copy))))) =
        0 := by sorry
