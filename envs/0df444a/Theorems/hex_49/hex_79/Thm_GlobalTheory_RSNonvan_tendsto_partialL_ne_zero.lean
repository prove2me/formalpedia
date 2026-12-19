-- Prove2me | Theorems.hex_49.hex_79.Thm_GlobalTheory_RSNonvan_tendsto_partialL_ne_zero
-- name    : GlobalTheory.RSNonvan.tendsto_partialL_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:41:19.86748+00:00
-- url     : https://prove2.me/theorems/4979fa00-485b-5bc9-aa80-ba410e8d1695
-- title:
--   RSNonvan: tendsto partial L ne zero
-- statement:
--   The RSNonvan construction uses the tendsto partial L ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergPartialLTendstoNeZeroAtOne.lean#L117-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergPartialLTendstoNeZeroAtOne.lean#L117-L203

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormulaStatement
import Definitions.hex_dd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenDirichletHasSumIteratedDeriv
import Definitions.hex_60.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOneLeNormPsumMultiset
import Definitions.hex_ac.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergGLnGLmPartialLEqDivEntireStatement
import Definitions.hex_98.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergSameDegreeMeromorphicContinuationStatement
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormProdSatakeParametersUnitaryEqOneStatement
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNormSqLtAbsNormUnitaryCuspStatement
import Definitions.hex_2d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRankinSelbergPlaceSetSupersetTotallyCoStatement
import Definitions.hex_e2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergFactorConjTendstoOneNeZeroStatement
import Definitions.hex_dc.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirichletSeriesExponentialSumConvergesStatement
import Definitions.hex_ca.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PartialRankinSelbergProductConjSwapRealStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLTendstoNeZeroAtOne
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
open GlobalTheory GlobalTheory.RSNonvan
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.RSNonvan.tendsto_partialL_ne_zero : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a b : ℕ) (σ : CG E a) (σ' : CG E b), 1 ≤ a → 1 ≤ b → σ.IsUnitary → σ'.IsUnitary → (⟨a, σ⟩ : Σ a, CG E a) ≠ ⟨b, σ'⟩ → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), UnrOutside T σ → UnrOutside T σ' → ∃ z : ℂ, z ≠ 0 ∧ Tendsto (fun x : ℝ => ∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, locL (Ideal.absNorm w.1.asIdeal) (sat σ w.1) ((sat σ' w.1).map (Units.map (starRingEnd ℂ).toMonoidHom)) (x : ℂ)) (𝓝[>] 1) (𝓝 z) := by sorry
