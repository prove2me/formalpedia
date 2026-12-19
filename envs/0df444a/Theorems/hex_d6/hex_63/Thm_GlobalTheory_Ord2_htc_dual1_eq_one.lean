-- Prove2me | Theorems.hex_d6.hex_63.Thm_GlobalTheory_Ord2_htc_dual1_eq_one
-- name    : GlobalTheory.Ord2.htc_dual1_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T17:46:14.733957+00:00
-- url     : https://prove2.me/theorems/d663b5c6-7d07-5391-ae75-d1ba23f58a6b
-- title:
--   Ord2: htc dual1 eq one
-- statement:
--   The Ord2 construction uses the htc dual1 eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CohomologyUnramifiedLift.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CohomologyUnramifiedLift.lean#L41-L45

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_f3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTwoCocycleReciprocityTrivialAtLastPlaceStatement
import Definitions.hex_fb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductUnramifiedClassesVanishesStatement
import Definitions.hex_0c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedCocycleKillsRootsStatement
import Definitions.hex_9d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAuxiliaryPrimeFrobeniusNearCommutatorStatement
import Definitions.hex_65.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryModStatement
import Definitions.hex_84.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalHeightFrobeniusPlaceStatement
import Definitions.hex_f8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharacterPrimeConductorDegreePrimePowStatement
import Definitions.hex_25.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocyclePairingLocallyConstantStatement
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalConditionsIndependentOfPlaceOverStatement
import Definitions.hex_23.hex_12.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqOfNatCastMem
import Definitions.hex_fc.hex_12.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CongruenceMulOfUnitFactor
import Definitions.hex_44.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemOfFinTwo
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOne
import Definitions.hex_ca.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenKerAndIsLocallyConstant
import Definitions.hex_42.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColRepApplyOfOne
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixesRootOfUnity
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CohomologyUnramifiedLift
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.htc_dual1_eq_one {W : R2 Ω l} {s : G ℚ Ω} (hs : s ∈ N0g W) : dual1 W s = 1 := by sorry
