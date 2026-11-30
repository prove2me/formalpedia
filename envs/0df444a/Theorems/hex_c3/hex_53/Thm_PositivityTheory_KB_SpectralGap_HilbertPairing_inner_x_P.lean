-- Prove2me | Theorems.hex_c3.hex_53.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_inner_x_P
-- name    : PositivityTheory.KB.SpectralGap.HilbertPairing.inner_x_P
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:58:57.292136+00:00
-- url     : https://prove2.me/theorems/c3536abe-05b8-53dc-8e1d-4cdc3073a50a
-- title:
--   Hilbert Pairing: inner x P
-- statement:
--   The Hilbert Pairing construction uses the inner x P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/ClosureBound.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/ClosureBound.lean#L48-L52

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
variable (W : Submodule ℝ H) [W.HasOrthogonalProjection]

theorem PositivityTheory.KB.SpectralGap.HilbertPairing.inner_x_P (x : H) : ⟪x, W.starProjection x⟫_ℝ = ‖W.starProjection x‖ ^ 2 := by sorry
