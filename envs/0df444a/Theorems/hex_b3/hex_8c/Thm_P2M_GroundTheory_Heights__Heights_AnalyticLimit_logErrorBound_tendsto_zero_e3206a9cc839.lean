-- Prove2me | Theorems.hex_b3.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_tendsto_zero_e3206a9cc839
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_tendsto_zero_e3206a9cc839
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:51:16.159582+00:00
-- url     : https://prove2.me/theorems/b38c1c0d-8801-4039-9b09-506f84a8d0ee
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit log Error Bound tendsto zero e3206a9cc839: P2 M Ground Theory Heights  Heights Analytic Limit log Error Bound tendsto zero e3206a9cc839
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit log Error Bound tendsto zero e3206a9cc839 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit log Error Bound tendsto zero e3206a9cc839 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L17-L25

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_tendsto_zero_e3206a9cc839 (C : ℝ) : Tendsto (errorWithLinear C) (𝓝[>] 0) (𝓝 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«logErrorBound_tendsto_zero» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_tendsto_zero_e3206a9cc839
