-- Prove2me | Theorems.hex_b7.hex_c7.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_abs_im_div_norm_sq_half_plane_point
-- name    : UpperTheory.Esk.UnipotentTruncatedIntegral.abs_im_div_norm_sq_half_plane_point
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:50.371469+00:00
-- url     : https://prove2.me/theorems/b7c71217-8280-49e4-a96b-7411bc174c6d
-- title:
--   Unipotent Truncated Integral: abs im div norm sq half plane point
-- statement:
--   The Unipotent Truncated Integral construction uses the abs im div norm sq half plane point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L57-L61

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTruncatedIntegral
open UpperTheory.Esk

theorem UpperTheory.Esk.UnipotentTruncatedIntegral.abs_im_div_norm_sq_half_plane_point (x y : ℝ) (hy : y ≠ 0) : |y| / ‖(pt x y hy).1‖ ^ 2 = (|y| * (1 + x ^ 2))⁻¹ := by sorry
