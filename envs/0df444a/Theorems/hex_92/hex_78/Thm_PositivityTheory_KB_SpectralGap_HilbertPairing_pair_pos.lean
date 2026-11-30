-- Prove2me | Theorems.hex_92.hex_78.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_pair_pos
-- name    : PositivityTheory.KB.SpectralGap.HilbertPairing.pair_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:59:15.75196+00:00
-- url     : https://prove2.me/theorems/92789f03-3aa5-4fad-bef9-2046b641dbd9
-- title:
--   Hilbert Pairing: pair pos
-- statement:
--   The Hilbert Pairing construction uses the pair pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/ClosureBound.lean#L59-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/ClosureBound.lean#L59-L92

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.HilbertPairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PositivityTheory.KB.SpectralGap.HilbertPairing.pair_pos (Wa Wb K : Submodule ℝ H) [Wa.HasOrthogonalProjection] [Wb.HasOrthogonalProjection]
    (hK : K ≤ Wa) (hang : ∀ u ∈ Wa, u ∈ Kᗮ → ∀ u' ∈ Wb, |⟪u, u'⟫_ℝ| ≤ 1 / 5 * (‖u‖ * ‖u'‖))
    (x : H) (hx : x ∈ Kᗮ) : 4 / 5 * ‖x‖ ^ 2 ≤ ‖q Wa x‖ ^ 2 + ‖q Wb x‖ ^ 2 := by sorry
