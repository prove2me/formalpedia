-- Prove2me | Theorems.hex_7a.hex_26.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__single_35749a679cbf
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__single_35749a679cbf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:40.67327+00:00
-- url     : https://prove2.me/theorems/7a26cb11-7d5d-553d-9bcd-0eacdabc0c0c
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  single 35749a679cbf: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  single 35749a679cbf
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  single 35749a679cbf construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  single 35749a679cbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L56-L59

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__single_35749a679cbf (V : Submodule ℂ M) (EM : Fin n → Fin n → Module.End ℂ MM) (φ : MM) (ℓ : V →ₗ[ℂ] ℂ)
    (w : List (Fin n × Fin n)) (c : Fin n) (v : V) :
    sθ V EM φ ℓ (Finsupp.single (w, c) v) = Pi.single c (ℓ v • wordE EM w φ) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«sθ_single» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__single_35749a679cbf
