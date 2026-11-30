-- Prove2me | Theorems.hex_81.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sT_single
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.sT_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:00:29.340727+00:00
-- url     : https://prove2.me/theorems/814c8478-eac3-557e-8a3a-b12cc137b90d
-- title:
--   Lem K: s T single
-- statement:
--   The Lem K construction uses the s T single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L52-L54

import Definitions.hex_f3.hex_0a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_MemEigenTensorSpaceIff
import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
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
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.sT_single (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M) (w : List (Fin n × Fin n))
    (c : Fin n) (v : V) : sT E V (Finsupp.single (w, c) v) = Pi.single c (wordE E w v) := by sorry
