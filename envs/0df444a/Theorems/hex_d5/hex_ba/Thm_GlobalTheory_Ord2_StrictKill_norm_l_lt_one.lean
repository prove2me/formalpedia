-- Prove2me | Theorems.hex_d5.hex_ba.Thm_GlobalTheory_Ord2_StrictKill_norm_l_lt_one
-- name    : GlobalTheory.Ord2.StrictKill.norm_l_lt_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T06:45:29.6531+00:00
-- url     : https://prove2.me/theorems/d5ba8fab-4e35-5b99-8453-2d5281ac22f5
-- title:
--   Strict Kill: norm l lt one
-- statement:
--   The Strict Kill construction uses the norm l lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StrictVanishingDualOfLiterature.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StrictVanishingDualOfLiterature.lean#L42-L44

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
import Theorems.hex_1e.hex_03.Thm_Formalism_DworkPowerSeriesWeights_norm_l_lt_one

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
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.StrictKill.norm_l_lt_one : ‖((l : ℕ) : Qbar l)‖ < 1 := by sorry
