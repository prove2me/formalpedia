-- Prove2me | Theorems.hex_b6.hex_af.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_s__Bc_24a13c2319dc
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_s__Bc_24a13c2319dc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:01.245596+00:00
-- url     : https://prove2.me/theorems/b6af5431-c9ef-59b4-b353-3985372190f5
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas s  Bc 24a13c2319dc: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas s  Bc 24a13c2319dc
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas s  Bc 24a13c2319dc construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas s  Bc 24a13c2319dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L94-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L94-L102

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_s__Bc_24a13c2319dc (EM : Fin n → Fin n → Module.End ℂ MM) (φ : MM) (ℓ : V →ₗ[ℂ] ℂ) (c : Fin n) (v : V)
    (L : List (Fin n × Fin n) →₀ ℂ) :
    sθ V EM φ ℓ (Bc V c v L) = Pi.single c (ℓ v • wOp EM L φ) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«KernelRelationLemmas».«sθ_Bc» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_s__Bc_24a13c2319dc
