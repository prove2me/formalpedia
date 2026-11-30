-- Prove2me | Theorems.hex_7e.hex_0a.Thm_UpperTheory_Esk_UnipotentTermsContribution_diag
-- name    : UpperTheory.Esk.UnipotentTermsContribution.diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:09.590928+00:00
-- url     : https://prove2.me/theorems/7e0ac5a9-745e-4b4c-acf6-2027a6ad22eb
-- title:
--   Unipotent Terms Contribution: diag
-- statement:
--   The Unipotent Terms Contribution construction uses the diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UnipotentTermsContributionProof.lean#L12-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UnipotentTermsContributionProof.lean#L12-L53

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_1b.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UnipotentTermsContributionProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTermsContribution
open UpperTheory.Esk

theorem UpperTheory.Esk.UnipotentTermsContribution.diag {F : Type} [Field F] (g : GL (Fin 2) F) (s : Fin 2 → F) (c : F)
    (hs : s ᵥ* (g : Matrix (Fin 2) (Fin 2) F) = c • s)
    (hd : (g : Matrix (Fin 2) (Fin 2) F).trace ^ 2 ≠ 4 * (g : Matrix (Fin 2) (Fin 2) F).det)
    (δ1 : GL (Fin 2) F) (h1 : ![0, 1] ᵥ* (δ1 : Matrix (Fin 2) (Fin 2) F) = s) :
    ∃ δ : GL (Fin 2) F, (δ * g * δ⁻¹) 0 1 = 0 ∧ (δ * g * δ⁻¹) 1 0 = 0 := by sorry
