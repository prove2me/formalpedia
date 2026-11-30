-- Prove2me | Theorems.hex_b1.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_tensorWord_prepend
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.tensorWord_prepend
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:39:55.41913+00:00
-- url     : https://prove2.me/theorems/b1a57f5a-371f-5999-8967-6fe05c544094
-- title:
--   Lem K: tensor Word prepend
-- statement:
--   The Lem K construction uses the tensor Word prepend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L113-L125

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.tensorWord_prepend (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M) (a b : Fin n)
    (x : KS (n := n) V) (c' : Fin n) :
    sT E V (Finsupp.mapDomain (fun p : List (Fin n × Fin n) × Fin n => ((a, b) :: p.1, p.2)) x) c' =
      E a b (sT E V x c') := by sorry
