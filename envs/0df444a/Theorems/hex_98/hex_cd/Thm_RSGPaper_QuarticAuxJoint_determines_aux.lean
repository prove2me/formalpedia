-- Prove2me | Theorems.hex_98.hex_cd.Thm_RSGPaper_QuarticAuxJoint_determines_aux
-- name    : RSGPaper.QuarticAuxJoint.determines_aux
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:30.203128+00:00
-- url     : https://prove2.me/theorems/98cd8a48-47b4-588c-8626-ffb8183b186e
-- title:
--   Auxiliary projection of a literal offset
-- statement:
--   The auxiliary joint guard rows force the projected data offset at a signed literal into the auxiliary image of the contracted derivative span, after the canonical first quadratic profile is accounted for.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticAuxJoint.determines_aux :
∀ {side : ℕ} (p : RSGPaper.QuarticSliceRead.Potential side),
  RSGPaper.QuarticDataTensor.HomogeneousBound p →
    ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
      RSGPaper.QuarticSliceRead.QuarticEntries p weight →
        ∀ (u : RSGPaper.QuarticLiteralDirection.Data side),
          (∃ slot sign, u = RSGPaper.QuarticLiteralDirection.literal slot sign) →
            (∀
                (ℓ :
                  RSGPaper.QuarticLiteralDirection.Data side →ₗ[RSGPaper.BooleanMonomials.Bit]
                    RSGPaper.BooleanMonomials.Bit)
                (annihilates : RSGPaper.QuarticAuxJoint.Ann u ℓ) (x : RSGPaper.QuarticLiteralDirection.Position side),
                RSGPaper.QuarticAuxSlope.measured p u ℓ ((RSGPaper.QuarticProjectedData.read side) x) +
                    (RSGPaper.QuarticAuxJoint.row u ℓ annihilates)
                      (RSGPaper.QuarticJointGuards.delta (RSGPaper.QuarticLiteralDirection.a u)
                        (RSGPaper.QuarticLiteralDirection.firstProfile side) x) =
                  0) →
              (RSGPaper.QuarticCoreProjection.auxPart side)
                  (RSGPaper.QuarticJointGuards.delta u (RSGPaper.CubicGauge.gradient p)
                    ((RSGPaper.QuarticProjectedData.read side) (RSGPaper.QuarticLiteralDirection.b u))) ∈
                RSGPaper.QuarticCoreHyperplane.contracted p u := by sorry
