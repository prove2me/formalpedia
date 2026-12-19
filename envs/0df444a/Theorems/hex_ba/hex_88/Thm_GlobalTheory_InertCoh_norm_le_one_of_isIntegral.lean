-- Prove2me | Theorems.hex_ba.hex_88.Thm_GlobalTheory_InertCoh_norm_le_one_of_isIntegral
-- name    : GlobalTheory.InertCoh.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:10:10.940702+00:00
-- url     : https://prove2.me/theorems/ba88d9b1-360a-5233-9d59-e25542b03cc5
-- title:
--   Inert Coh: norm le one of is Integral
-- statement:
--   The Inert Coh construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShiftedCocycleLimitIntegral.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShiftedCocycleLimitIntegral.lean#L21-L42

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_1d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecomposition
import Definitions.hex_c3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCoc
import Definitions.hex_03.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormCompatibleSystemFrobeniusEqZeroStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfPadicAlgClUniformApproxStatement
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralCoboundaryWildInertiaAwayFromLStatement
import Definitions.hex_0c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaCocycleEqZeroOfVanishWildTameGeneratorStatement
import Definitions.hex_c5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FgInertiaCocyclesModCoboundariesCoefRingStatement
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShiftedCocycleLimitIntegral
import Theorems.hex_f1.hex_07.Thm_GlobalTheory_EmbThroughCompletion_norm_le_one_of_isIntegral
import Theorems.hex_5f.hex_48.Thm_GlobalTheory_HeckeVal_norm_le_one_of_isIntegral
import Theorems.hex_d8.hex_13.Thm_GlobalTheory_SplitEmbSep_norm_le_one_of_isIntegral
import Theorems.hex_89.hex_1d.Thm_PI_ProdFormulaE_TrIntP_norm_le_one_of_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory GlobalTheory.InertCoh
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.InertCoh.norm_le_one_of_isIntegral (x : PadicAlgCl l) (hx : IsIntegral ℤ_[l] x) : ‖x‖ ≤ 1 := by sorry
