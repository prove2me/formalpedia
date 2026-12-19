-- Prove2me | Theorems.hex_bd.hex_b5.Thm_GlobalTheory_InertCoh_norm_le_one_of_mem_O
-- name    : GlobalTheory.InertCoh.norm_le_one_of_mem_O
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T13:17:54.539482+00:00
-- url     : https://prove2.me/theorems/bdb5eb6f-559b-53b5-9369-573a837fcc07
-- title:
--   Inert Coh: norm le one of mem O
-- statement:
--   The Inert Coh construction uses the norm le one of mem O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShiftedCocycleLimitIntegral.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShiftedCocycleLimitIntegral.lean#L44-L45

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

theorem GlobalTheory.InertCoh.norm_le_one_of_mem_O (c : Coef l) {x : Qbar l} (hx : x ∈ c.O) : ‖x‖ ≤ 1 := by sorry
