-- Prove2me | Theorems.hex_88.hex_a1.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_prodShift_eeV_of_capelli__136ed77bdf04
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_prodShift_eeV_of_capelli__136ed77bdf04
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:41:44.014132+00:00
-- url     : https://prove2.me/theorems/88a1abfa-47f8-525f-8909-386511c3aeb9
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K prod Shift ee V of capelli  136ed77bdf04: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K prod Shift ee V of capelli  136ed77bdf04
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K prod Shift ee V of capelli  136ed77bdf04 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K prod Shift ee V of capelli  136ed77bdf04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L330-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L330-L338

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_prodShift_eeV_of_capelli__136ed77bdf04 {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
    (E : Fin n → Fin n → Module.End ℂ M) (hE : IsGlRep E) (θ : Fin n → ℝ) (S : Submodule ℂ M)
    (hC : ∀ ω : ℂ, ∀ y ∈ S, Capelli.capelliC E ω y = (∏ t, (ω + ((θ t : ℝ) : ℂ))) • y)
    (f : Fin n → M) (hf : ∀ c, f c ∈ S) : prodShift (eeV E) θ f = 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«prodShift_eeV_of_capelli'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_prodShift_eeV_of_capelli__136ed77bdf04
