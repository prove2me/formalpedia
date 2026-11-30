-- Prove2me | Theorems.hex_99.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_kdF
-- name    : ReciprocityTheory.ChartRestriction.DS.continuous_kdF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:29:27.731331+00:00
-- url     : https://prove2.me/theorems/993effb1-df7e-5974-bf15-d327aa12cbbd
-- title:
--   DS: continuous kd F
-- statement:
--   The DS construction uses the continuous kd F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/KDensB.lean#L247-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/KDensB.lean#L247-L248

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
open Set Topology
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.continuous_kdF : Continuous (kdF N) := by sorry
