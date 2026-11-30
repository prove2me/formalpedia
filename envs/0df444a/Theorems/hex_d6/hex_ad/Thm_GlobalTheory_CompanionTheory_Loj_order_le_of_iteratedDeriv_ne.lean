-- Prove2me | Theorems.hex_d6.hex_ad.Thm_GlobalTheory_CompanionTheory_Loj_order_le_of_iteratedDeriv_ne
-- name    : GlobalTheory.CompanionTheory.Loj.order_le_of_iteratedDeriv_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:26.463894+00:00
-- url     : https://prove2.me/theorems/d6ada9f8-cbab-4b12-838b-372acd00fd9a
-- title:
--   Loj: order le of iterated Deriv ne
-- statement:
--   The Loj construction uses the order le of iterated Deriv ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L104-L110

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

theorem GlobalTheory.CompanionTheory.Loj.order_le_of_iteratedDeriv_ne {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) {d : ℕ}
    (hd : iteratedDeriv d h z ≠ 0) : analyticOrderAt h z ≤ d := by sorry
