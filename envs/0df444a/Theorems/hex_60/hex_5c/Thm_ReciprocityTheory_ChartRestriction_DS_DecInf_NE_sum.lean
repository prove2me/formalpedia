-- Prove2me | Theorems.hex_60.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_sum
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.NE_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T17:03:14.92046+00:00
-- url     : https://prove2.me/theorems/605ce1dc-58fa-5982-bb94-bb46d6e8f14a
-- title:
--   Dec Inf: NE sum
-- statement:
--   The Dec Inf construction uses the NE sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/FormBSelfLe.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/FormBSelfLe.lean#L41-L48

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_79.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FormBSelfLe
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
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.NE_sum (E : Fin n → Fin n → Module.End ℂ D) (j : ℕ) {ι : Type*} (s : Finset ι) (x : ι → D) :
    NE E j (∑ i ∈ s, x i) ≤ ∑ i ∈ s, NE E j (x i) := by sorry
