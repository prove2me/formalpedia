-- Prove2me | Theorems.hex_98.hex_4f.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HPol_pmat_zero__94d46e285702
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_HPol_pmat_zero__94d46e285702
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:27:33.635893+00:00
-- url     : https://prove2.me/theorems/984fbd05-417c-5fb8-a029-2fcfe95f4cf4
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS HPol pmat zero  94d46e285702: P2 M Reciprocity Theory Chart Restriction DS HPol pmat zero  94d46e285702
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS HPol pmat zero  94d46e285702 construction uses the P2 M Reciprocity Theory Chart Restriction DS HPol pmat zero  94d46e285702 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/HaarPolB.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/HaarPolB.lean#L14-L15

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_HPol_pmat_zero__94d46e285702 (ε : Fin n → Bool) : pmat (0 : PCoord ε → ℂ) = 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«HPol».«pmat_zero'» := P2M_ReciprocityTheory_ChartRestriction_DS_HPol_pmat_zero__94d46e285702
