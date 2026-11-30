-- Prove2me | Theorems.hex_a4.hex_54.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_isOpen_nonzero_1c81c4e5d500
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_isOpen_nonzero_1c81c4e5d500
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:03.957237+00:00
-- url     : https://prove2.me/theorems/a4548fee-238d-5589-8409-1484c75c87d9
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart is Open nonzero 1c81c4e5d500: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart is Open nonzero 1c81c4e5d500
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart is Open nonzero 1c81c4e5d500 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart is Open nonzero 1c81c4e5d500 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L14-L25

import Mathlib
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLaplacianLogGrowth
import Definitions.hex_dd.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineLaplace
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology InnerProductSpace Laplacian MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_isOpen_nonzero_1c81c4e5d500 : IsOpen {z : (Σ k : Unit, PBlk 2 k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«isOpen_nonzero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_isOpen_nonzero_1c81c4e5d500
