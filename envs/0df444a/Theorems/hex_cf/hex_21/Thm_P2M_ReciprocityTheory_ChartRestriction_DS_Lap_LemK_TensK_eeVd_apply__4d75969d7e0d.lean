-- Prove2me | Theorems.hex_cf.hex_21.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_eeVd_apply__4d75969d7e0d
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_eeVd_apply__4d75969d7e0d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:46:47.534421+00:00
-- url     : https://prove2.me/theorems/cf210a1e-c563-45ec-8738-dfad137363f0
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K ee Vd apply  4d75969d7e0d: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K ee Vd apply  4d75969d7e0d
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K ee Vd apply  4d75969d7e0d construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K ee Vd apply  4d75969d7e0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L23-L25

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_eeVd_apply__4d75969d7e0d (E : Fin n → Fin n → Module.End ℂ M) (f : Fin n → M) (d : Fin n) :
    eeVd E f d = -∑ c, E d c (f c) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TensK».«eeVd_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_eeVd_apply__4d75969d7e0d
