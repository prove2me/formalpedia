-- Prove2me | Theorems.hex_6f.hex_37.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_ICD_ext_apply__14f5fa256d76
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_ICD_ext_apply__14f5fa256d76
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:24:10.620156+00:00
-- url     : https://prove2.me/theorems/6f3718c7-46a0-5887-9edd-a827eb0563bc
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS ICD ext apply  14f5fa256d76: P2 M Reciprocity Theory Chart Restriction DS ICD ext apply  14f5fa256d76
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS ICD ext apply  14f5fa256d76 construction uses the P2 M Reciprocity Theory Chart Restriction DS ICD ext apply  14f5fa256d76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/InfCharDataA.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/InfCharDataA.lean#L56-L57

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.ICD
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {C₁ : Submodule ℂ H₁} [C₁.HasOrthogonalProjection] {C₂ : Submodule ℂ H₂}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_ICD_ext_apply__14f5fa256d76 (U : C₁ ≃ₗᵢ[ℂ] C₂) (z : C₁) : ext U (z : H₁) = ((U z : C₂) : H₂) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«ICD».«ext_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_ICD_ext_apply__14f5fa256d76
