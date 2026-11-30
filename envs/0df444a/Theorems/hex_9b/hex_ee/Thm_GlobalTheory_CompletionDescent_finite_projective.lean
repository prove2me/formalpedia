-- Prove2me | Theorems.hex_9b.hex_ee.Thm_GlobalTheory_CompletionDescent_finite_projective
-- name    : GlobalTheory.CompletionDescent.finite_projective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:53.59351+00:00
-- url     : https://prove2.me/theorems/9beee7ad-d642-57db-a56f-d9644107e518
-- title:
--   Completion Descent: finite projective
-- statement:
--   The Completion Descent construction uses the finite projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteProjective.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteProjective.lean#L14-L33

import Mathlib
import Definitions.hex_64.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonOfAdicCompletionTensorStatement
import Definitions.hex_18.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocalizationAndCompletionStatement
import Definitions.hex_f7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientFlatOfCompletionFlatStatement
import Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulRegularTensorOfQuotientFlatStatement
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOfLocalizationFlatStatement
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationProjectiveKernelFiniteStatement
import Definitions.hex_73.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionFlatKernelFiniteStatement
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompletionDescent

theorem GlobalTheory.CompletionDescent.finite_projective : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M], IsSMulRegular A f → IsSMulRegular M f → Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) → Module.Projective (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) → Module.Finite (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) → Module.Projective (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) → Module.Finite A M ∧ Module.Projective A M := by sorry
