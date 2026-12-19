-- Prove2me | Theorems.hex_53.hex_c7.Thm_GlobalTheory_KZ_ESmod_map_mem_smul_top
-- name    : GlobalTheory.KZ.ESmod.map_mem_smul_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:51:36.503322+00:00
-- url     : https://prove2.me/theorems/53c7bd6e-e023-58a5-b7b2-650c15a88721
-- title:
--   ESmod: map mem smul top
-- statement:
--   The ESmod construction uses the map mem smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraFrobeniusQuadraticModPrimePow.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerShimuraFrobeniusQuadraticModPrimePow.lean#L27-L32

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_9c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommGaloisActionModularTowerStatement
import Definitions.hex_96.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerModularUnitStatement
import Definitions.hex_eb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFiniteStatement
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_10.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MobToGQScalar
import Definitions.hex_58.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalMulApply
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLaws
import Definitions.hex_e6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommonLevelSpanMultiple
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueModPrimePowDiamondIndepende
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiFunctionSubMemOfColumnsCongr
import Definitions.hex_43.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharacterFrobV
import Definitions.hex_f4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumActUpperRep
import Definitions.hex_15.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitEvalEqKummerClass
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraFrobeniusQuadraticModPrimePow
import Theorems.hex_9c.hex_f4.Thm_Formalism_NG_IdemLiftAlt_map_mem_smul_top
import Theorems.hex_bc.hex_10.Thm_GlobalTheory_LevStab_map_mem_smul_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ESmod
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ESmod.map_mem_smul_top {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (I : Ideal R) (φ : A →ₗ[R] B) {x : A} (hx : x ∈ I • (⊤ : Submodule R A)) :
    φ x ∈ I • (⊤ : Submodule R B) := by sorry
