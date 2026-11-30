-- Prove2me | Theorems.hex_a5.hex_9f.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_pt_val
-- name    : UpperTheory.Esk.UnipotentTruncatedIntegral.pt_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:07:53.588805+00:00
-- url     : https://prove2.me/theorems/a59f26ab-bfa2-4cbc-be54-7e9494ede3de
-- title:
--   Unipotent Truncated Integral: pt val
-- statement:
--   The Unipotent Truncated Integral construction uses the pt val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L14-L14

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

theorem UpperTheory.Esk.UnipotentTruncatedIntegral.pt_val (x y : ℝ) (hy : y ≠ 0) : (pt x y hy).1 = (y : ℂ) * ((x : ℂ) + Complex.I) := by sorry
