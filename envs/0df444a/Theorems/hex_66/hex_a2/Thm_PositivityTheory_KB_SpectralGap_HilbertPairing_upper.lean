-- Prove2me | Theorems.hex_66.hex_a2.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_upper
-- name    : PositivityTheory.KB.SpectralGap.HilbertPairing.upper
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:59:05.808078+00:00
-- url     : https://prove2.me/theorems/66a23407-a48e-5a6d-8fef-eb334ff8de06
-- title:
--   Hilbert Pairing: upper
-- statement:
--   The Hilbert Pairing construction uses the upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/ClosureBound.lean#L173-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/ClosureBound.lean#L173-L223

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

theorem PositivityTheory.KB.SpectralGap.HilbertPairing.upper (W₁ W₂ W₃ : Submodule ℝ H) [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection]
    [W₃.HasOrthogonalProjection]
    (hcl : ∀ z ∈ (W₁ ⊓ W₂ ⊓ W₃)ᗮ, 3 / 5 * ‖z‖ ^ 2 ≤ ‖q W₁ z‖ ^ 2 + ‖q W₂ z‖ ^ 2 + ‖q W₃ z‖ ^ 2)
    (v w : H) (hv : v ∈ W₁ ⊓ W₂) (hvp : v ∈ (W₁ ⊓ W₂ ⊓ W₃)ᗮ) (hw : w ∈ W₁ ⊓ W₃)
    (hwp : w ∈ (W₁ ⊓ W₂ ⊓ W₃)ᗮ) : ⟪v, w⟫_ℝ ≤ 2 / 5 * (‖v‖ * ‖w‖) := by sorry
