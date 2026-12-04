-- Prove2me | Theorems.hex_61.hex_b9.Thm_P2M_GlobalTheory_GLq_GenericConstituent_wh_mul_const__650237993af3
-- name    : P2M_GlobalTheory_GLq_GenericConstituent_wh_mul_const__650237993af3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:55.313317+00:00
-- url     : https://prove2.me/theorems/61b945f1-be54-50ce-bc41-4ace4af56dab
-- title:
--   P2 M Global Theory GLq Generic Constituent wh mul const  650237993af3: P2 M Global Theory GLq Generic Constituent wh mul const  650237993af3
-- statement:
--   The P2 M Global Theory GLq Generic Constituent wh mul const  650237993af3 construction uses the P2 M Global Theory GLq Generic Constituent wh mul const  650237993af3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGenericConstituentHarishChandraCuspidal.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGenericConstituentHarishChandraCuspidal.lean#L27-L32

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_e6.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentral
import Definitions.hex_ce.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BernsteinZelevinskyDerivativeHarishChandraProduct
import Definitions.hex_d6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionPosOfCuspidalCharacterStatement
import Definitions.hex_13.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGenericConstituentHarishChandraCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GenericConstituent
variable {g : ℕ} [Fact g.Prime]

theorem P2M_GlobalTheory_GLq_GenericConstituent_wh_mul_const__650237993af3 (ψ : AddChar (ZMod g) ℂ) {n : ℕ} (c : ℂ) (f : Gn g n → ℂ) :
    wh ψ (fun x => f x * c) = wh ψ f * c := by sorry

alias «GlobalTheory».«GLq».«GenericConstituent».«wh_mul_const'» := P2M_GlobalTheory_GLq_GenericConstituent_wh_mul_const__650237993af3
