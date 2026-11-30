-- Prove2me | Theorems.hex_49.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ell_tendsto_atTop_8ba01e6e708d
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_ell_tendsto_atTop_8ba01e6e708d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:29.610654+00:00
-- url     : https://prove2.me/theorems/49a7d452-06cc-46bc-b407-f3faa457bd1f
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit ell tendsto at Top 8ba01e6e708d: P2 M Ground Theory Heights  Heights Analytic Limit ell tendsto at Top 8ba01e6e708d
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit ell tendsto at Top 8ba01e6e708d construction uses the P2 M Ground Theory Heights  Heights Analytic Limit ell tendsto at Top 8ba01e6e708d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L14-L15

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax Mollifier)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errE errorWithLinear ell)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_ell_tendsto_atTop_8ba01e6e708d : Tendsto ell (𝓝[>] 0) atTop := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«ell_tendsto_atTop» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_ell_tendsto_atTop_8ba01e6e708d
