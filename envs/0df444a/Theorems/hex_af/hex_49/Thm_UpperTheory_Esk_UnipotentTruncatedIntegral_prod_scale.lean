-- Prove2me | Theorems.hex_af.hex_49.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_prod_scale
-- name    : UpperTheory.Esk.UnipotentTruncatedIntegral.prod_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:08:03.808133+00:00
-- url     : https://prove2.me/theorems/af495ce7-0774-4213-8394-113ec2530c50
-- title:
--   Unipotent Truncated Integral: prod scale
-- statement:
--   The Unipotent Truncated Integral construction uses the prod scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L63-L68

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

theorem UpperTheory.Esk.UnipotentTruncatedIntegral.prod_scale {I : Type} [Fintype I] [Nonempty I] (y : I → ℝ) (t : ℝ) (ht : 0 < t) :
    (∏ v, |t * y v|) ^ ((Fintype.card I : ℝ)⁻¹) = t * (∏ v, |y v|) ^ ((Fintype.card I : ℝ)⁻¹) := by sorry
