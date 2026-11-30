-- Prove2me | Theorems.hex_83.hex_bd.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_tensV_apply__8b966fb99af2
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_tensV_apply__8b966fb99af2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:41:38.014275+00:00
-- url     : https://prove2.me/theorems/83bd14d0-87dd-591f-9cc2-7469d2da696d
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas tens V apply  8b966fb99af2: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas tens V apply  8b966fb9
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas tens V apply  8b966fb99af2 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas tens V apply  8b966fb99af2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean#L17-L20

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_tensV_apply__8b966fb99af2 (E : Fin n → Fin n → Module.End ℂ M) (a b : Fin n) (f : Fin n → M) (c : Fin n) :
    tensV E a b f c = E a b (f c) + (if c = a then f b else 0) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TwistedDualLemmas».«tensV_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_tensV_apply__8b966fb99af2
