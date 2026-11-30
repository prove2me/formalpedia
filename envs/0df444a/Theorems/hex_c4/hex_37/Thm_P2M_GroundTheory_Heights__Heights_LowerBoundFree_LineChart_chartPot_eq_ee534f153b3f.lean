-- Prove2me | Theorems.hex_c4.hex_37.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_chartPot_eq_ee534f153b3f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_chartPot_eq_ee534f153b3f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:41:25.157517+00:00
-- url     : https://prove2.me/theorems/c43789f8-75a0-5a02-a8c0-6239b952d167
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart chart Pot eq ee534f153b3f: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart chart Pot eq ee534f153b3f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart chart Pot eq ee534f153b3f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart chart Pot eq ee534f153b3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L82-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L82-L99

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_chartPot_eq_ee534f153b3f (A : HermLine (PBlk 2)) (L : (Fin (1 + 1) → ℂ) ≃ₗ[ℂ] (((k : Unit) → PBlk 2 k) → ℂ))
    {w : ℂ} (hw : w ≠ 0) : chartPot A L w = (A.a () : ℝ) * Real.log ‖w‖ + chartPotInf A L w⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«chartPot_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_chartPot_eq_ee534f153b3f
