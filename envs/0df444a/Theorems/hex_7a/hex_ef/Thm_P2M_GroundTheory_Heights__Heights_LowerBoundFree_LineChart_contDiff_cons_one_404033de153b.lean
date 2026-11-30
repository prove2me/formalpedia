-- Prove2me | Theorems.hex_7a.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_cons_one_404033de153b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_cons_one_404033de153b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:06.332438+00:00
-- url     : https://prove2.me/theorems/7aefbeba-7ac8-5e86-a11e-fb375bb65b48
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff cons one 404033de153b: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff cons one 404033de153b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff cons one 404033de153b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart cont Diff cons one 404033de153b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L37-L43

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_cons_one_404033de153b : ContDiff ℂ 2 fun w : ℂ => (Fin.cons 1 (fun _ => w) : Fin (1 + 1) → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«contDiff_cons_one» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_contDiff_cons_one_404033de153b
