-- Prove2me | Theorems.hex_7f.hex_6e.Thm_GlobalTheory_StabUnfold_translate_inter_null
-- name    : GlobalTheory.StabUnfold.translate_inter_null
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:18:49.62229+00:00
-- url     : https://prove2.me/theorems/7f6e3f8a-61f4-5b5f-a1db-7704efc7464c
-- title:
--   Stab Unfold: translate inter null
-- statement:
--   The Stab Unfold construction uses the translate inter null property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralTsumCosetsFundamentalDomainEqCovol.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralTsumCosetsFundamentalDomainEqCovol.lean#L10-L27

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_a1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqMeasureInterFundamentalDom
import Definitions.hex_5d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTsumCosetsFundamentalDomainEqCovol
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabUnfold

theorem GlobalTheory.StabUnfold.translate_inter_null {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (Γ : Subgroup G)
    (μ : Measure G) (fund : Set G) (hμ : ∀ γ ∈ Γ, μ.map (fun y => γ * y) = μ) (hf : MeasurableSet fund)
    (hd : ∀ γ ∈ Γ, γ ≠ 1 → μ ((fun y => γ * y) '' fund ∩ fund) = 0) {a b : G} (ha : a ∈ Γ) (hb : b ∈ Γ)
    (hab : a ≠ b) :
    μ ((fun y => a⁻¹ * y) ⁻¹' fund ∩ (fun y => b⁻¹ * y) ⁻¹' fund) = 0 := by sorry
