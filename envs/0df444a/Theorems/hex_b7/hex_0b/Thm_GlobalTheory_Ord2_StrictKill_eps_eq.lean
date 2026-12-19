-- Prove2me | Theorems.hex_b7.hex_0b.Thm_GlobalTheory_Ord2_StrictKill_eps_eq
-- name    : GlobalTheory.Ord2.StrictKill.eps_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T06:44:44.947+00:00
-- url     : https://prove2.me/theorems/b70bc5b0-3e0b-529f-898b-2ab30f45958e
-- title:
--   Strict Kill: eps eq
-- statement:
--   The Strict Kill construction uses the eps eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StrictVanishingDualOfLiterature.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StrictVanishingDualOfLiterature.lean#L78-L81

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_82.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCochainsGlueGlobalStatement
import Definitions.hex_fb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductUnramifiedClassesVanishesStatement
import Definitions.hex_65.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryModStatement
import Definitions.hex_63.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisCocycleIntegralAfterScalingStatement
import Definitions.hex_6b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductDualTwistIsTwoCocycleUnramifiedStatement
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDualCocycleCoboundaryOfVanishOnFixingStatement
import Definitions.hex_39.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenbergOrdinaryOfVanishingOnCycloKernelStatement
import Definitions.hex_8d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightCommutatorInvarianceStatement
import Definitions.hex_dc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommutatorDetNonzeroStatement
import Definitions.hex_71.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CohomologyUnramifiedLiftStatement
import Definitions.hex_a2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocyclePairAlternatingNeOnCycloKernelStatement
import Definitions.hex_49.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EulerSystemTameClassScaleEnlargeCoefficientsStatement
import Definitions.hex_55.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherRest
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealEqComap
import Definitions.hex_9e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StrictVanishingDualOfLiterature
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_27.hex_9d.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_Dens_EtaPartialSums_eps_eq
import Theorems.hex_75.hex_e8.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A0_eps_eq
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_9b.hex_08.Thm_Formalism_MainNotions_G_CountingStatementReduction_eps_eq
import Theorems.hex_0c.hex_0a.Thm_PI_UnitaryDimensionFormula_FrameX_eps_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.StrictKill
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.Ord2.StrictKill.eps_eq (s : G ℚ Ω) :
    eps l s = algebraMap ℤ_[l] (PadicAlgCl l) ((cycZ ℚ Ω l s : ℤ_[l]ˣ) : ℤ_[l]) := by sorry
