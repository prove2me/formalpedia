-- Prove2me | Theorems.hex_8e.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_measurePreserving_second_reorder
-- name    : ReciprocityTheory.ChartRestriction.DS.ChartWRAux.measurePreserving_second_reorder
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:55.598131+00:00
-- url     : https://prove2.me/theorems/8ed93da0-0d2c-5774-83c9-887590b09662
-- title:
--   Chart WRAux: measure Preserving second reorder
-- statement:
--   The Chart WRAux construction uses the measure Preserving second reorder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/ChartWRA.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/ChartWRA.lean#L69-L72

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_6e.hex_0a.Def_Lemmata_CurryModusPonens_CurryMp
import Definitions.hex_78.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ChartWRA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.ChartWRAux
variable {N : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volTri
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volUCo

theorem ReciprocityTheory.ChartRestriction.DS.ChartWRAux.measurePreserving_second_reorder : MeasurePreserving (e2 (N := N)) volume volume := by sorry
