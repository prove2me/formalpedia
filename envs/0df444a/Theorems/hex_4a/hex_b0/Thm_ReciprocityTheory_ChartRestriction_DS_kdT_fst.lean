-- Prove2me | Theorems.hex_4a.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_kdT_fst
-- name    : ReciprocityTheory.ChartRestriction.DS.kdT_fst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:29:27.606532+00:00
-- url     : https://prove2.me/theorems/4ab00919-6ffe-5bb8-9716-4f653cd53cb3
-- title:
--   DS: kd T fst
-- statement:
--   The DS construction uses the kd T fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/KDensB.lean#L169-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/KDensB.lean#L169-L169

import Definitions.hex_d3.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensA
import Definitions.hex_eb.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.kdT_fst (ε : Fin n → Bool) (w : KCo ε) : (kdT ε w).1 = kdCoS ε w true := by sorry
