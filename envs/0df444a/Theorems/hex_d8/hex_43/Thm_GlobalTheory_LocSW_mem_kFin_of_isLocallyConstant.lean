-- Prove2me | Theorems.hex_d8.hex_43.Thm_GlobalTheory_LocSW_mem_kFin_of_isLocallyConstant
-- name    : GlobalTheory.LocSW.mem_kFin_of_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:10:44.972642+00:00
-- url     : https://prove2.me/theorems/d843a50d-76ca-50a5-b9dc-3a6c8b7ef927
-- title:
--   Loc SW: mem k Fin of is Locally Constant
-- statement:
--   The Loc SW construction uses the mem k Fin of is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemKFinOfIsLocallyConstant.lean#L164-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemKFinOfIsLocallyConstant.lean#L164-L169

import Mathlib
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory GlobalTheory.LocSW
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) (om : G →* Module.End ℂ V) (K : Subgroup G)
variable {S om K}

theorem GlobalTheory.LocSW.mem_kFin_of_isLocallyConstant [TopologicalSpace G] (hK : IsCompact (K : Set G)) {φ : V} (hφ : φ ∈ S)
    (h : IsLocallyConstant fun g => om g φ) : φ ∈ kFin S om K := by sorry
