-- Prove2me | Theorems.hex_96.hex_56.Thm_UpperTheory_Esk_DiagonalTermsContribution_diagz
-- name    : UpperTheory.Esk.DiagonalTermsContribution.diagz
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:04:28.493861+00:00
-- url     : https://prove2.me/theorems/9656ac1b-9c34-490d-84fb-6cec41e5e06e
-- title:
--   Diagonal Terms Contribution: diagz
-- statement:
--   The Diagonal Terms Contribution construction uses the diagz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean#L45-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTermsContributionProof.lean#L45-L67

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_12.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalTermsContribution
open UpperTheory.Esk

theorem UpperTheory.Esk.DiagonalTermsContribution.diagz (g : GL (Fin 2) ℝ) (h : 4 * (g : Matrix (Fin 2) (Fin 2) ℝ).det < (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2) :
    ∃ g0 : GL (Fin 2) ℝ, (g0⁻¹ * g * g0) 0 1 = 0 ∧ (g0⁻¹ * g * g0) 1 0 = 0 ∧ (g0⁻¹ * g * g0) 0 0 ≠ (g0⁻¹ * g * g0) 1 1 := by sorry
