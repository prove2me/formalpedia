-- Prove2me | Theorems.hex_d1.hex_ac.Thm_GlobalTheory_CompanionTheory_Loj_continuous_line
-- name    : GlobalTheory.CompanionTheory.Loj.continuous_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:38.210205+00:00
-- url     : https://prove2.me/theorems/d1ac049d-bd48-42c6-ba8c-55f7820d9e61
-- title:
--   Loj: continuous line
-- statement:
--   The Loj construction uses the continuous line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L79-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L79-L79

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

theorem GlobalTheory.CompanionTheory.Loj.continuous_line (y v : E) : Continuous (fun ζ : ℂ => y + ζ • v) := by sorry
