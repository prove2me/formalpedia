-- Prove2me | Theorems.hex_be.hex_07.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_frameNorm_smul
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.frameNorm_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:42.561492+00:00
-- url     : https://prove2.me/theorems/be075e0b-dcf8-5541-9951-88af6201c46a
-- title:
--   Frame Height Scaling: frame Norm smul
-- statement:
--   The Frame Height Scaling construction uses the frame Norm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L66-L71

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField MeasureTheory GlobalTheory.ChowHt GlobalTheory.HeightUnique ReciprocityTheory.MultiplicativeHeights
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.frameNorm_smul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (x : Fin N → ℂ) : frameNorm (c • A) x = ‖c⁻¹‖ * frameNorm A x := by sorry
