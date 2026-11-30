-- Prove2me | Theorems.hex_67.hex_53.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_eeV_apply__d363d1ec87e4
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_eeV_apply__d363d1ec87e4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:41:39.468729+00:00
-- url     : https://prove2.me/theorems/67539fdc-3afe-5edc-a6e5-d25d518f1abb
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas ee V apply  d363d1ec87e4: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas ee V apply  d363d1ec87e4
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas ee V apply  d363d1ec87e4 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas ee V apply  d363d1ec87e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean#L27-L29

import Definitions.hex_d4.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CompRevRev
import Definitions.hex_ff.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensVdApply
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_eeV_apply__d363d1ec87e4 (E : Fin n → Fin n → Module.End ℂ M) (f : Fin n → M) (d : Fin n) :
    eeV E f d = ∑ c, E c d (f c) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TwistedDualLemmas».«eeV_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_eeV_apply__d363d1ec87e4
