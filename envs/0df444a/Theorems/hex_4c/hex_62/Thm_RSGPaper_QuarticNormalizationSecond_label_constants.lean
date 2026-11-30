-- Prove2me | Theorems.hex_4c.hex_62.Thm_RSGPaper_QuarticNormalizationSecond_label_constants
-- name    : RSGPaper.QuarticNormalizationSecond.label_constants
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:30.280187+00:00
-- url     : https://prove2.me/theorems/4c625742-7ad1-5919-81d0-48444d129caf
-- title:
--   Constant labels in the local witness subspace
-- statement:
--   A derivative-closed local witness subspace containing the derivatives of a normalized primary profile contains the constant labels needed to recenter it. The final block of the second profile obeys the guard support constraint.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticNormalizationSecond.label_constants :
∀ {side : ℕ}
  (S :
    Submodule RSGPaper.BooleanMonomials.Bit
      (RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side)),
  RSGPaper.QuarticNormalizationData.DifferenceClosed S →
    ∀ (f : RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side),
      (∀ (a : RSGPaper.QuarticLiteralDirection.Position side), RSGPaper.QuarticJointGuards.delta a f ∈ S) →
        ∀ (p : RSGPaper.BooleanMonomials.Coefficients (RSGPaper.QuarticChannelLayout.dataWidth side))
          (L :
            RSGPaper.QuarticLiteralDirection.Position side →ₗ[RSGPaper.BooleanMonomials.Bit]
              RSGPaper.QuarticLiteralDirection.Position side),
          RSGPaper.QuarticNormalizationData.Shape f p L →
            RSGPaper.QuarticDataTensor.HomogeneousBound p →
              ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
                RSGPaper.QuarticSliceRead.QuarticEntries p weight →
                  0 < side →
                    ∀ (z : RSGPaper.QuarticCanonicalProfiles.Label side),
                      z.2.2 ∈ RSGPaper.QuarticSecondSupport.allowed side →
                        z ∈ RSGPaper.QuarticNativeWitnessSpace.constants S := by sorry
