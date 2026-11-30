-- Prove2me | Theorems.hex_7a.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_dpb_shc_neg
-- name    : ReciprocityTheory.ChartRestriction.DS.dpb_shc_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:05:49.081284+00:00
-- url     : https://prove2.me/theorems/7a542d23-30ea-4a34-a7a4-60edf0e5331b
-- title:
--   DS: dpb shc neg
-- statement:
--   The DS construction uses the dpb shc neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbC.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbC.lean#L91-L95

import Definitions.hex_cf.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbA
import Definitions.hex_52.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbB
import Definitions.hex_29.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbC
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

theorem ReciprocityTheory.ChartRestriction.DS.dpb_shc_neg (u : ℝ) : shc (-u) = shc u := by sorry
