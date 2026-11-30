-- Prove2me | Theorems.hex_c4.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_maDensity_eq_laplacian_29ff55529c31
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_maDensity_eq_laplacian_29ff55529c31
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:05.112081+00:00
-- url     : https://prove2.me/theorems/c47ce5fc-eec6-5aa8-b504-7a424766834d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart ma Density eq laplacian 29ff55529c31: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart ma Density eq laplacian 29ff55529c
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart ma Density eq laplacian 29ff55529c31 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart ma Density eq laplacian 29ff55529c31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L101-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L101-L116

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_maDensity_eq_laplacian_29ff55529c31 {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (y : Fin 1 → ℂ) :
    maDensity (fun _ y' => u (y' 0)) y = Δ u (y 0) / (2 * Real.pi) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«maDensity_eq_laplacian» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_maDensity_eq_laplacian_29ff55529c31
