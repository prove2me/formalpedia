-- Prove2me | Theorems.hex_ad.hex_6e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_tensVd_apply__49a8050d7770
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_tensVd_apply__49a8050d7770
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:53.087247+00:00
-- url     : https://prove2.me/theorems/ad6e1260-b936-5606-bd4a-5d5731ab5197
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K tens Vd apply  49a8050d7770: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K tens Vd apply  49a8050d7770
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K tens Vd apply  49a8050d7770 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K tens Vd apply  49a8050d7770 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L15-L17

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_ff.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CasimirTensVd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS Finset
open ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TensK
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_tensVd_apply__49a8050d7770 (E : Fin n → Fin n → Module.End ℂ M) (a b : Fin n) (f : Fin n → M) (c : Fin n) :
    tensVd E a b f c = E a b (f c) - (if c = b then f a else 0) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TensK».«tensVd_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_tensVd_apply__49a8050d7770
