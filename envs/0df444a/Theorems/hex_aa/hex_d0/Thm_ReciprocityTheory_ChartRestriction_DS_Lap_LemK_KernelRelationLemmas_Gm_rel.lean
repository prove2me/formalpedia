-- Prove2me | Theorems.hex_aa.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_Gm_rel
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas.Gm_rel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:39:18.499077+00:00
-- url     : https://prove2.me/theorems/aad081e0-dee3-55fb-92e6-d155ab21d336
-- title:
--   Kernel Relation Lemmas: Gm rel
-- statement:
--   The Kernel Relation Lemmas construction uses the Gm rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L415-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L415-L423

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas.Gm_rel (a b c d : Fin n) :
    Gm V a b * Gm V c d - Gm V c d * Gm V a b =
      (if b = c then Gm V a d else 0) - (if d = a then Gm V c b else 0) := by sorry
