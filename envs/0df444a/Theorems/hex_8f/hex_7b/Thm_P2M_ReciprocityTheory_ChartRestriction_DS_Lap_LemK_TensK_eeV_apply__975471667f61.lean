-- Prove2me | Theorems.hex_8f.hex_7b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_eeV_apply__975471667f61
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_eeV_apply__975471667f61
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:45:03.140285+00:00
-- url     : https://prove2.me/theorems/8f7b7019-b446-4c67-86e4-ad5fff8adb6b
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K ee V apply  975471667f61: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K ee V apply  975471667f61
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K ee V apply  975471667f61 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K ee V apply  975471667f61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L19-L21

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_eeV_apply__975471667f61 (E : Fin n → Fin n → Module.End ℂ M) (f : Fin n → M) (d : Fin n) :
    eeV E f d = ∑ c, E c d (f c) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TensK».«eeV_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_eeV_apply__975471667f61
