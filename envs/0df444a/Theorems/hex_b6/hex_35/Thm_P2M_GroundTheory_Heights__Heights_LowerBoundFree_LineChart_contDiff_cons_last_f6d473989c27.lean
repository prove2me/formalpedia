-- Prove2me | Theorems.hex_b6.hex_35.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_cons_last_f6d473989c27
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_cons_last_f6d473989c27
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:41:25.192165+00:00
-- url     : https://prove2.me/theorems/b635fd57-fe26-5f8f-8be5-9f29afdba592
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff cons last f6d473989c27: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff cons last f6d473989c27
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff cons last f6d473989c27 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff cons last f6d473989c27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L45-L51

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_cons_last_f6d473989c27 : ContDiff ℂ 2 fun t : ℂ => (Fin.cons t (fun _ => 1) : Fin (1 + 1) → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«contDiff_cons_last» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_cons_last_f6d473989c27
