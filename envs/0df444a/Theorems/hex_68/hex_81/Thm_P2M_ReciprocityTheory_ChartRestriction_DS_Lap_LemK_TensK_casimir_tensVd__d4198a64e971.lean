-- Prove2me | Theorems.hex_68.hex_81.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_tensVd__d4198a64e971
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_tensVd__d4198a64e971
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:01.894574+00:00
-- url     : https://prove2.me/theorems/6881d665-2eac-5296-877a-9d13d40aa8ac
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir tens Vd  d4198a64e971: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir tens Vd  d4198a64e971
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir tens Vd  d4198a64e971 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir tens Vd  d4198a64e971 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L70-L77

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_tensVd__d4198a64e971 (E : Fin n → Fin n → Module.End ℂ M) (f : Fin n → M) :
    casimir (tensVd E) f = (fun c => casimir E (f c)) + (n : ℂ) • f + (2 : ℂ) • eeVd E f := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TensK».«casimir_tensVd'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_tensVd__d4198a64e971
