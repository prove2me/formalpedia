-- Prove2me | Theorems.hex_79.hex_1f.Thm_RSGPaper_QuarticNormalizeGuards_normalizes
-- name    : RSGPaper.QuarticNormalizeGuards.normalizes
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:51:50.484186+00:00
-- url     : https://prove2.me/theorems/791f8d56-7d2d-585a-b6f7-71a63da0838f
-- title:
--   Normal form imposed by the quartic guards
-- statement:
--   A profile that vanishes at zero and satisfies the guard laws can be centered so that its first component is canonical and its data component comes from a potential obeying the fixed-row and distinct-group constraints.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNormalizeGuards.normalizes :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (j : RSGPaper.QuarticGraphSteps.Channel)
  (copy : Bool) (f : RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side),
  RSGPaper.QuarticGuardLaws.Holds clauses j copy f →
    f 0 = 0 →
      ∃ (c : RSGPaper.QuarticLiteralDirection.Position side) (p :
        RSGPaper.BooleanMonomials.Coefficients (RSGPaper.QuarticChannelLayout.dataWidth side)),
        have g := RSGPaper.QuarticNormalizeProfile.centered f c;
        RSGPaper.QuarticNormalizeGuards.first g = RSGPaper.QuarticLiteralDirection.firstProfile side ∧
          RSGPaper.QuarticNormalizeGuards.dataProfile g = RSGPaper.QuarticCanonicalData.profile p ∧
            RSGPaper.QuarticFixedRows.Constrained p ∧
              (∀ (S : Finset (Fin (RSGPaper.QuarticChannelLayout.dataWidth side))),
                  p S ≠ 0 → Set.InjOn (RSGPaper.QuarticLiteralDirection.group side) ↑S) ∧
                ∀ (S : Finset (Fin (RSGPaper.QuarticChannelLayout.dataWidth side))), 4 < S.card → p S = 0 := by sorry
