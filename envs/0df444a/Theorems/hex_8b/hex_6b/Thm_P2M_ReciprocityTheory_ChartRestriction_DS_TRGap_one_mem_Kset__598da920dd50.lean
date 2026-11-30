-- Prove2me | Theorems.hex_8b.hex_6b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_one_mem_Kset__598da920dd50
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_one_mem_Kset__598da920dd50
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:43:09.264087+00:00
-- url     : https://prove2.me/theorems/8b6b2603-514e-548d-be90-7f93df54ffb9
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap one mem Kset  598da920dd50: P2 M Reciprocity Theory Chart Restriction DS TRGap one mem Kset  598da920dd50
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap one mem Kset  598da920dd50 construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap one mem Kset  598da920dd50 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TsubValInjective.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TsubValInjective.lean#L70-L71

import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_one_mem_Kset__598da920dd50 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Kset ε := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«one_mem_Kset'» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_one_mem_Kset__598da920dd50
