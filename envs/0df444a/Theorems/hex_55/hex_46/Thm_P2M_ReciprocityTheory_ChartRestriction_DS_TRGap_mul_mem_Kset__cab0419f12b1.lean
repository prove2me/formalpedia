-- Prove2me | Theorems.hex_55.hex_46.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_mul_mem_Kset__cab0419f12b1
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_mul_mem_Kset__cab0419f12b1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:43:19.270034+00:00
-- url     : https://prove2.me/theorems/554631fc-4d1e-542b-bd70-b51dea109081
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap mul mem Kset  cab0419f12b1: P2 M Reciprocity Theory Chart Restriction DS TRGap mul mem Kset  cab0419f12b1
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap mul mem Kset  cab0419f12b1 construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap mul mem Kset  cab0419f12b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TsubValInjective.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TsubValInjective.lean#L73-L74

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_mul_mem_Kset__cab0419f12b1 {a b : Matrix (Fin n) (Fin n) ℂ} (ha : a ∈ Kset ε) (hb : b ∈ Kset ε) : a * b ∈ Kset ε := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«mul_mem_Kset'» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_mul_mem_Kset__cab0419f12b1
