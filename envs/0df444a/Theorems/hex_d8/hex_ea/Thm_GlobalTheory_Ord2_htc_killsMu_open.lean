-- Prove2me | Theorems.hex_d8.hex_ea.Thm_GlobalTheory_Ord2_htc_killsMu_open
-- name    : GlobalTheory.Ord2.htc_killsMu_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T17:56:57.667996+00:00
-- url     : https://prove2.me/theorems/d8eaf459-f093-5b7f-9aea-0f5767f3e803
-- title:
--   Ord2: htc kills Mu open
-- statement:
--   The Ord2 construction uses the htc kills Mu open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CohomologyUnramifiedLift.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CohomologyUnramifiedLift.lean#L105-L107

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
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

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

theorem GlobalTheory.Ord2.htc_killsMu_open [IsAlgClosure ℚ Ω] (C : Type) [Group C] (N : ℕ) (ψ : G ℚ Ω →* C) (hN : N ≠ 0)
    (h : KillsMu N ψ) : IsOpen (ψ.ker : Set (G ℚ Ω)) ∧ IsLocallyConstant ψ := by sorry
