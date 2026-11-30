-- Prove2me | Theorems.hex_a7.hex_ac.Thm_GlobalTheory_CompanionTheory_Loj_analyticAt_line
-- name    : GlobalTheory.CompanionTheory.Loj.analyticAt_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:24.425268+00:00
-- url     : https://prove2.me/theorems/a7ac2edf-301c-4e57-be01-35a7422e9068
-- title:
--   Loj: analytic At line
-- statement:
--   The Loj construction uses the analytic At line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L81-L82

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

theorem GlobalTheory.CompanionTheory.Loj.analyticAt_line (y v : E) (z : ℂ) : AnalyticAt ℂ (fun ζ : ℂ => y + ζ • v) z := by sorry
