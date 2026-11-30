-- Prove2me | Theorems.hex_5b.hex_62.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_cond_iff
-- name    : UpperTheory.Esk.UnipotentTruncatedIntegral.cond_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:13:04.653144+00:00
-- url     : https://prove2.me/theorems/5b623ec8-b959-5c7e-a343-afff0d33e58e
-- title:
--   Unipotent Truncated Integral: cond iff
-- statement:
--   The Unipotent Truncated Integral construction uses the cond iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L49-L55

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

theorem UpperTheory.Esk.UnipotentTruncatedIntegral.cond_iff (Py Q h1 h2 T : ℝ) (hPy : 0 < Py) (hQ : 0 < Q) (hh1 : 0 < h1) (hT : 0 < T) :
    (Py * h1 ≤ T ∧ (Py * Q)⁻¹ * h2 ≤ T) ↔ (h2 / T / Q ≤ Py ∧ Py ≤ T / h1) := by sorry
