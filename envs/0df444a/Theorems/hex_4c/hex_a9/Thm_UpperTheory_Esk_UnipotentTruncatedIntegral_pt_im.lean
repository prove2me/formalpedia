-- Prove2me | Theorems.hex_4c.hex_a9.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_pt_im
-- name    : UpperTheory.Esk.UnipotentTruncatedIntegral.pt_im
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:07:26.941803+00:00
-- url     : https://prove2.me/theorems/4ca9340b-cdfd-43bb-83c2-a72b93fa346c
-- title:
--   Unipotent Truncated Integral: pt im
-- statement:
--   The Unipotent Truncated Integral construction uses the pt im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L12-L12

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

theorem UpperTheory.Esk.UnipotentTruncatedIntegral.pt_im (x y : ℝ) (hy : y ≠ 0) : (pt x y hy).1.im = y := by sorry
