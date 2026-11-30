-- Prove2me | Theorems.hex_7e.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_segre_3308d76581d8
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_segre_3308d76581d8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:33:28.297268+00:00
-- url     : https://prove2.me/theorems/7ee93f87-e3a6-52e0-a109-8021541d3973
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift segre 3308d76581d8: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift segre 3308d76581d8
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift segre 3308d76581d8 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift segre 3308d76581d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L25-L28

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_segre_3308d76581d8 (z : (Σ k : Unit, PBlk 2 k) → ℂ) : lineLift (segre z) = z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«lineLift_segre» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_segre_3308d76581d8
