-- Prove2me | Theorems.hex_9e.hex_72.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_segre_lineLift_a20bd1e129b6
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_segre_lineLift_a20bd1e129b6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:28.234196+00:00
-- url     : https://prove2.me/theorems/9e727bd9-ffae-51d8-846d-1cd8295780cd
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart segre line Lift a20bd1e129b6: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart segre line Lift a20bd1e129b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart segre line Lift a20bd1e129b6 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart segre line Lift a20bd1e129b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L20-L23

import Mathlib
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_segre_lineLift_a20bd1e129b6 (w : ((k : Unit) → PBlk 2 k) → ℂ) : segre (lineLift w) = w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«segre_lineLift» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_segre_lineLift_a20bd1e129b6
