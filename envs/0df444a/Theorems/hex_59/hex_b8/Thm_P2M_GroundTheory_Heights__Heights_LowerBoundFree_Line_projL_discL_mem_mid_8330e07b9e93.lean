-- Prove2me | Theorems.hex_59.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projL_discL_mem_mid_8330e07b9e93
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projL_discL_mem_mid_8330e07b9e93
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:38:48.493132+00:00
-- url     : https://prove2.me/theorems/59b8124d-19ac-5dcb-bb58-5176af8b4def
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line proj L disc L mem mid 8330e07b9e93: P2 M Ground Theory Heights  Heights Lower Bound Free Line proj L disc L mem mid 8330e07b9e93
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line proj L disc L mem mid 8330e07b9e93 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line proj L disc L mem mid 8330e07b9e93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StNbarLeviChart.lean#L39-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StNbarLeviChart.lean#L39-L58

import Mathlib
import Definitions.hex_a2.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ChartVel
import Definitions.hex_25.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarLeviChart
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
open ReciprocityTheory.AnForm (levi)
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GroundTheory.Heights₂.Heights (CP)
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projL_discL_mem_mid_8330e07b9e93 : projL (discL 0) ∈ cpMid 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«projL_discL_mem_mid» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_projL_discL_mem_mid_8330e07b9e93
