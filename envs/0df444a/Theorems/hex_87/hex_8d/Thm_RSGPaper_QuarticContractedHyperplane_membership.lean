-- Prove2me | Theorems.hex_87.hex_8d.Thm_RSGPaper_QuarticContractedHyperplane_membership
-- name    : RSGPaper.QuarticContractedHyperplane.membership
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:43:24.145905+00:00
-- url     : https://prove2.me/theorems/878dc972-85b4-52bf-8c22-57485333d64a
-- title:
--   Membership in the contracted core hyperplane
-- statement:
--   For a potential satisfying the degree and quartic-entry conditions and nonzero core vectors, membership in the contracted subspace is equivalent to the stated orthogonality and remaining-coordinate conditions.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticContractedHyperplane.membership :
∀ {side : ℕ} (p : RSGPaper.QuarticSliceRead.Potential side),
  RSGPaper.QuarticDataTensor.HomogeneousBound p →
    ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
      RSGPaper.QuarticSliceRead.QuarticEntries p weight →
        ∀ (u : RSGPaper.QuarticChannelLayout.Group → RSGPaper.QuarticSliceRead.FieldAt side),
          (∀ (g : RSGPaper.QuarticChannelLayout.Group), u g ≠ 0) →
            ∀ (x : RSGPaper.QuarticSliceRead.Data side),
              x ∈ RSGPaper.QuarticCoreHyperplane.contracted p (RSGPaper.QuarticCoreCoordinates.coreVectors u) ↔
                RSGPaper.CubicGauge.dot (RSGPaper.QuarticCoreCoordinates.coreVectors u) x = 0 ∧
                  (RSGPaper.QuarticCoreProjection.auxPart side) x ∈
                    RSGPaper.QuarticCoreHyperplane.contracted p (RSGPaper.QuarticCoreCoordinates.coreVectors u) := by sorry
