-- Prove2me | Theorems.hex_69.hex_de.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sES_df1cf8594020
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sES_df1cf8594020
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:41:42.343259+00:00
-- url     : https://prove2.me/theorems/69de3250-76e3-5112-8131-622a43826688
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  s ES df1cf8594020: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  s ES df1cf8594020
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  s ES df1cf8594020 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  s ES df1cf8594020 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L95-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L95-L111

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sES_df1cf8594020 (V : Submodule ℂ M) (EM : Fin n → Fin n → Module.End ℂ MM) (φ : MM) (ℓ : V →ₗ[ℂ] ℂ)
    (x : KS (n := n) V) : sθ V EM φ ℓ (sES V x) = eeV EM (sθ V EM φ ℓ x) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«sθ_sES» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sES_df1cf8594020
