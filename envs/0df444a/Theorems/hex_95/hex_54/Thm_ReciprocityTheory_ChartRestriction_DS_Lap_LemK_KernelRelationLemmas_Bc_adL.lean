-- Prove2me | Theorems.hex_95.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_Bc_adL
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas.Bc_adL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:30:28.034964+00:00
-- url     : https://prove2.me/theorems/955420e4-4495-5352-b8e1-a7ed14b0b1fa
-- title:
--   Kernel Relation Lemmas: Bc ad L
-- statement:
--   The Kernel Relation Lemmas construction uses the Bc ad L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L174-L179

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Definitions.hex_bc.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestWeightLiftLemmas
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
variable (V : Submodule ℂ M)
variable (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (hV : IsKStableSub ε E V)

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas.Bc_adL (a b c d : Fin n) (v : V) (w : List (Fin n × Fin n)) :
    Bc V d v (Finsupp.mapDomain (· :: w) (adL a b (c, d))) =
      (if b = c then Finsupp.single ((a, d) :: w, d) v else 0) -
        (if d = a then Finsupp.single ((c, b) :: w, d) v else 0) := by sorry
