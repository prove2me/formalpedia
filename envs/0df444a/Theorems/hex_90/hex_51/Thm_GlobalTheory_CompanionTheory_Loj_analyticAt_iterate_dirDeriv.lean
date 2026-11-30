-- Prove2me | Theorems.hex_90.hex_51.Thm_GlobalTheory_CompanionTheory_Loj_analyticAt_iterate_dirDeriv
-- name    : GlobalTheory.CompanionTheory.Loj.analyticAt_iterate_dirDeriv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:23:43.180134+00:00
-- url     : https://prove2.me/theorems/9051c98e-4be1-4f83-a1d9-4f36ab43dba9
-- title:
--   Loj: analytic At iterate dir Deriv
-- statement:
--   The Loj construction uses the analytic At iterate dir Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L71-L77

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Loj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.CompanionTheory.Loj.analyticAt_iterate_dirDeriv (v : E) {h : E → ℂ} {y : E} (hh : AnalyticAt ℂ h y) (k : ℕ) :
    AnalyticAt ℂ ((dirDeriv v)^[k] h) y := by sorry
