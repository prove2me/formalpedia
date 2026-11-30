-- Prove2me | Theorems.hex_6f.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_eventually_pos_38da5712f5e5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_eventually_pos_38da5712f5e5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:31:42.957053+00:00
-- url     : https://prove2.me/theorems/6faaa607-f81a-4092-9df9-bfc0fa63044d
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit log Error Bound eventually pos 38da5712f5e5: P2 M Ground Theory Heights  Heights Analytic Limit log Error Bound eventually pos 38da5712f5e5
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit log Error Bound eventually pos 38da5712f5e5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit log Error Bound eventually pos 38da5712f5e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L27-L33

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_eventually_pos_38da5712f5e5 (C : ℝ) (hC : 0 < C) :
    ∀ᶠ t in 𝓝[>] 0, 0 < t ∧ 0 < errorWithLinear C t ∧ C * t ≤ errorWithLinear C t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«logErrorBound_eventually_pos» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_eventually_pos_38da5712f5e5
