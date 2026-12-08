-- Prove2me | Theorems.hex_5e.hex_75.Thm_GlobalTheory_CellCompare_isFundamentalDomain_of_map
-- name    : GlobalTheory.CellCompare.isFundamentalDomain_of_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T07:02:13.90742+00:00
-- url     : https://prove2.me/theorems/5e757f18-5d4d-5870-89d7-ea39b32f824f
-- title:
--   Cell Compare: is Fundamental Domain of map
-- statement:
--   The Cell Compare construction uses the is Fundamental Domain of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralQuotientComparisonFundamentalDomains.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralQuotientComparisonFundamentalDomains.lean#L9-L19

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqOfSetLIntegralEq
import Definitions.hex_c0.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralQuotientComparisonFundamentalDomains
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CellCompare

theorem GlobalTheory.CellCompare.isFundamentalDomain_of_map {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G)
    (H : Subgroup G) (Γ : Subgroup H) (𝓕 : Set G)
    (h : IsFundamentalDomain (Γ.map H.subtype) 𝓕 μ) : IsFundamentalDomain Γ 𝓕 μ := by sorry
