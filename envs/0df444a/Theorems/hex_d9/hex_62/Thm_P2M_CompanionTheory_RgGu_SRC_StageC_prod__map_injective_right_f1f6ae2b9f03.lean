-- Prove2me | Theorems.hex_d9.hex_62.Thm_P2M_CompanionTheory_RgGu_SRC_StageC_prod__map_injective_right_f1f6ae2b9f03
-- name    : P2M_CompanionTheory_RgGu_SRC_StageC_prod__map_injective_right_f1f6ae2b9f03
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:24:27.592233+00:00
-- url     : https://prove2.me/theorems/d9624cde-538c-58a4-afc7-a1e7eeb3603b
-- title:
--   P2 M Companion Theory Rg Gu SRC Stage C prod  map injective right f1f6ae2b9f03: P2 M Companion Theory Rg Gu SRC Stage C prod  map injective right f1f6ae2b9f03
-- statement:
--   The P2 M Companion Theory Rg Gu SRC Stage C prod  map injective right f1f6ae2b9f03 construction uses the P2 M Companion Theory Rg Gu SRC Stage C prod  map injective right f1f6ae2b9f03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/StageC.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/StageC.lean#L47-L57

import Mathlib
import Definitions.hex_fc.hex_8f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegRepOf
import Definitions.hex_8f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeCuspidalPairLength
import Definitions.hex_44.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdMapInjective
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d6.hex_57.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_StageC
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel CompanionTheory.Pf1.SegRepC
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.SRC
open CompanionTheory.RgGu.SRC.StageC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_CompanionTheory_RgGu_SRC_StageC_prod__map_injective_right_f1f6ae2b9f03 (r t : ℕ) {U W W' : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (σ : Representation ℂ (GL (Fin r) k) U)
    (ρ : Representation ℂ (GL (Fin t) k) W) (ρ' : Representation ℂ (GL (Fin t) k) W')
    (f : ρ.IntertwiningMap ρ') (hf : Function.Injective f) :
    ∃ F : (prod₂ σ ρ).IntertwiningMap (prod₂ σ ρ'), Function.Injective F := by sorry

alias «CompanionTheory».«RgGu».«SRC».«StageC».«prod₂_map_injective_right» := P2M_CompanionTheory_RgGu_SRC_StageC_prod__map_injective_right_f1f6ae2b9f03
