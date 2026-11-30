-- Prove2me | Theorems.hex_4e.hex_0a.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_DS_DecInf_dSW_smooth_33c8075a6ef7e896
-- name    : P2M_RH_ReciprocityTheory_ChartRestriction_DS_DecInf_dSW_smooth_33c8075a6ef7e896
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:55:33.999387+00:00
-- url     : https://prove2.me/theorems/4e0a0984-8bae-5dc9-b912-20d0e26a23b9
-- title:
--   P2 M RH Reciprocity Theory Chart Restriction DS Dec Inf d SW smooth 33c8075a6ef7e896: P2 M RH Reciprocity Theory Chart Restriction DS Dec Inf d SW smooth 33c8075a6ef7e896
-- statement:
--   The P2 M RH Reciprocity Theory Chart Restriction DS Dec Inf d SW smooth 33c8075a6ef7e896 construction uses the P2 M RH Reciprocity Theory Chart Restriction DS Dec Inf d SW smooth 33c8075a6ef7e896 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/KsetMulConj.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/KsetMulConj.lean#L29-L35

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_65.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KsetMulConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_RH_ReciprocityTheory_ChartRestriction_DS_DecInf_dSW_smooth_33c8075a6ef7e896 (hσ : IsURepOn (UJset ε) σ) {w : List (Matrix (Fin n) (Fin n) ℂ)} (hw : ∀ X ∈ w, inG ε X)
    {v : H} (hv : IsSmoothVecU ε σ v) : IsSmoothVecU ε σ (dSW σ w v) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«DecInf».«dSW_smooth» := P2M_RH_ReciprocityTheory_ChartRestriction_DS_DecInf_dSW_smooth_33c8075a6ef7e896
