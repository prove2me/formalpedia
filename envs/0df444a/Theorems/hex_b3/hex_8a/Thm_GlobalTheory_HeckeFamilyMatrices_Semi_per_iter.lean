-- Prove2me | Theorems.hex_b3.hex_8a.Thm_GlobalTheory_HeckeFamilyMatrices_Semi_per_iter
-- name    : GlobalTheory.HeckeFamilyMatrices.Semi.per_iter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:26:15.671855+00:00
-- url     : https://prove2.me/theorems/b38a1eb0-040b-5d57-a5dc-424790db1446
-- title:
--   Semi: per iter
-- statement:
--   The Semi construction uses the per iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSemisimpleGeneralisedEigenNewformGamma1Gamm.lean#L94-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSemisimpleGeneralisedEigenNewformGamma1Gamm.lean#L94-L118

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_bd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraConjCocyclesCoboundariesPeriodSmul
import Definitions.hex_c6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeBoundMain
import Definitions.hex_e5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraDecompositionCocycleStatement
import Definitions.hex_52.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormsEqZeroOfPeriodSubConjCoboundaryStatement
import Definitions.hex_8b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundariesStatement
import Definitions.hex_63.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeriodMapEquivariantStatement
import Definitions.hex_38.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevelStatement
import Definitions.hex_7a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConjStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty
import Definitions.hex_fb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TqFSemisimple
import Definitions.hex_49.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondGenEigenEigen
import Definitions.hex_ef.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashSmulPos
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_75.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGamStatement
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCuspFormGamma1InterGamma0Statement
import Definitions.hex_36.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorPreservesModularFormGamma1InterGamStatement
import Definitions.hex_d3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsZeroAtFinsetSum
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_c0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSemisimpleGeneralisedEigenNewformGamma1Gamm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_79.hex_9a.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_per
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Semi

theorem GlobalTheory.HeckeFamilyMatrices.Semi.per_iter (Γ : Subgroup SL(2, ℤ)) (k : ℕ) (A : Module.End ℂ (Γ → ℂ[X])) (F : (ℍ → ℂ) → ℍ → ℂ)
    (hB : ∀ z ∈ B1 Γ (k - 2), A z ∈ B1 Γ (k - 2))
    (hM : ∀ f : ModularForm Γ (k : ℤ), ∃ f' : ModularForm Γ (k : ℤ), ⇑f' = F ⇑f)
    (hE : ∀ f : ModularForm Γ (k : ℤ), per Γ (k - 2) (F ⇑f) - A (per Γ (k - 2) ⇑f) ∈ B1 Γ (k - 2))
    (a : ℂ) (n : ℕ) : ∀ f : ModularForm Γ (k : ℤ),
      ((A - a • 1) ^ n) (per Γ (k - 2) ⇑f) - per Γ (k - 2) ((fun G => F G - a • G)^[n] ⇑f) ∈ B1 Γ (k - 2) := by sorry
