-- Prove2me | Theorems.hex_73.hex_d6.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_LowestWeightLiftLemmas_sA_single__7bb5fc131e60
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_LowestWeightLiftLemmas_sA_single__7bb5fc131e60
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:24:22.029513+00:00
-- url     : https://prove2.me/theorems/73d69832-3684-5365-bc08-a9bdb2e2ceca
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Lowest Weight Lift Lemmas s A single  7bb5fc131e60: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Lowest Weight Lift Lemmas s A single
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Lowest Weight Lift Lemmas s A single  7bb5fc131e60 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Lowest Weight Lift Lemmas s A single  7bb5fc131e60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LiftHighestWeightVector.lean#L70-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LiftHighestWeightVector.lean#L70-L81

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Definitions.hex_4f.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_InnerCompactWordActionAdjoint
import Definitions.hex_59.hex_58.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LiftHighestWeightVector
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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_LowestWeightLiftLemmas_sA_single__7bb5fc131e60 (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M)
    (hV : IsKStableSub ε E V) (a b : Fin n) (p : List (Fin n × Fin n) × Fin n) (v : V) :
    sA ε E V hV a b (Finsupp.single p v) =
      (∑ w' ∈ (adLW a b p.1).support, adLW a b p.1 w' • Finsupp.single (w', p.2) v) +
      (if h : ε a = ε b then Finsupp.single p ⟨E a b v, hV a b h v v.2⟩ else 0) +
      (if p.2 = b then Finsupp.single (p.1, a) v else 0) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«LowestWeightLiftLemmas».«sA_single'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_LowestWeightLiftLemmas_sA_single__7bb5fc131e60
