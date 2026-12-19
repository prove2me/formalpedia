-- Prove2me | Theorems.hex_63.hex_f8.Thm_GlobalTheory_CayleyHamiltonSmallCoefficients_small_coeffs
-- name    : GlobalTheory.CayleyHamiltonSmallCoefficients.small_coeffs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:35:40.22786+00:00
-- url     : https://prove2.me/theorems/63f8f04a-4459-5995-83c4-d42ec2738699
-- title:
--   Cayley Hamilton Small Coefficients: small coeffs
-- statement:
--   The Cayley Hamilton Small Coefficients construction uses the small coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CayleyHamiltonHeckeEigenvectorEveryGaloisElement.lean#L26-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CayleyHamiltonHeckeEigenvectorEveryGaloisElement.lean#L26-L55

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_0a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSet
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_9c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommGaloisActionModularTowerStatement
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Definitions.hex_5c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraFrobeniusQuadraticModPrimePowStatement
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFinite
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixingMulFrobAt
import Definitions.hex_d7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRelationOfFrobApprox
import Definitions.hex_58.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalMulApply
import Definitions.hex_70.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CayleyHamiltonHeckeEigenvectorEveryGaloisElement
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.CayleyHamiltonSmallCoefficients

theorem GlobalTheory.CayleyHamiltonSmallCoefficients.small_coeffs (l : ℕ) [Fact l.Prime] {M U n : Type} [AddCommGroup M] [Module ℤ_[l] M] [Fintype n]
    (b : n → U → AdicCompletion (idl l) M) (hb : LinearIndependent ℤ_[l] b) (k : ℕ) :
    ∃ m : ℕ, ∀ a : n → ℤ_[l], (∀ u, (∑ j, a j • b j) u ∈
      (idl l) ^ m • (⊤ : Submodule ℤ_[l] (AdicCompletion (idl l) M))) → ∀ j, a j ∈ (idl l) ^ k := by sorry
