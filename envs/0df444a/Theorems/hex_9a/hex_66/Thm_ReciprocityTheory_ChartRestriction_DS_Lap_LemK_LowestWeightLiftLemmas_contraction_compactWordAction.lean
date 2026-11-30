-- Prove2me | Theorems.hex_9a.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_LowestWeightLiftLemmas_contraction_compactWordAction
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.LowestWeightLiftLemmas.contraction_compactWordAction
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:28:34.256659+00:00
-- url     : https://prove2.me/theorems/9a669d65-60af-5564-baff-1e1fc105d2bf
-- title:
--   Lowest Weight Lift Lemmas: contraction compact Word Action
-- statement:
--   The Lowest Weight Lift Lemmas construction uses the contraction compact Word Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LiftHighestWeightVector.lean#L44-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LiftHighestWeightVector.lean#L44-L60

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Definitions.hex_4f.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_InnerCompactWordActionAdjoint
import Definitions.hex_59.hex_58.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LiftHighestWeightVector
import Theorems.hex_b5.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_contraction_compactWordAction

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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.LowestWeightLiftLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.LowestWeightLiftLemmas.contraction_compactWordAction (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M)
    (hV : IsKStableSub ε E V) (hE : IsGlRep E) (a b : Fin n) (hab : ε a = ε b)
    (x : KS (n := n) V) (d : Fin n) : sT E V (Cone.compactWordAction ε E V hV a b x) d = E a b (sT E V x d) := by sorry
