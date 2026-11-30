-- Prove2me | Theorems.hex_84.hex_c5.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_pt_congr
-- name    : UpperTheory.Esk.UnipotentTruncatedIntegral.pt_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:07:36.639219+00:00
-- url     : https://prove2.me/theorems/84c54089-ee14-57b6-9625-8e3ac8575eda
-- title:
--   Unipotent Truncated Integral: pt congr
-- statement:
--   The Unipotent Truncated Integral construction uses the pt congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L22-L23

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

theorem UpperTheory.Esk.UnipotentTruncatedIntegral.pt_congr {x x' y y' : ℝ} (hx : x = x') (hy : y = y') (h : y ≠ 0) (h' : y' ≠ 0) : pt x y h = pt x' y' h' := by sorry
