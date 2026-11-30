-- Prove2me | Theorems.hex_68.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_HPol_volume_gco_isAddHaar
-- name    : ReciprocityTheory.ChartRestriction.DS.HPol.volume_gco_isAddHaar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:27:50.893338+00:00
-- url     : https://prove2.me/theorems/68854176-e65b-5740-a13e-b237b9d8c837
-- title:
--   HPol: volume gco is Add Haar
-- statement:
--   The HPol construction uses the volume gco is Add Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/HaarPolB.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/HaarPolB.lean#L153-L157

import Definitions.hex_5b.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_HaarPolA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_HaarPolB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HPol
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.HPol.volume_gco_isAddHaar (ε : Fin n → Bool) : (volume : Measure (GCo ε)).IsAddHaarMeasure := by sorry
