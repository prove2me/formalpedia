-- Prove2me | Theorems.hex_4e.hex_a1.Thm_RSGPaper_QuarticCancellation_can_cancel
-- name    : RSGPaper.QuarticCancellation.can_cancel
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:43:20.881194+00:00
-- url     : https://prove2.me/theorems/4ea18c50-07b5-50c0-a368-e67ffb64286d
-- title:
--   Cancellation within the difference-closed subspace
-- statement:
--   If a function's translated differences lie in the given difference-closed subspace and its data component has the stated form, the cancellation construction preserves the required membership relations.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticCancellation.can_cancel :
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
                    ∀ (a : RSGPaper.QuarticLiteralDirection.Position side),
                      RSGPaper.QuarticCoreHyperplane.contracted p ((RSGPaper.QuarticProjectedData.read side) a) ≤
                        RSGPaper.QuarticCancellation.attainable S a := by sorry
