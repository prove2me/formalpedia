-- Prove2me | Theorems.hex_66.hex_dc.Thm_GlobalTheory_CompanionTheory_Loj_one_variable
-- name    : GlobalTheory.CompanionTheory.Loj.one_variable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:35.839634+00:00
-- url     : https://prove2.me/theorems/66dcbd6c-2149-4d3b-bcd5-f518cb59a3be
-- title:
--   Loj: one variable
-- statement:
--   The Loj construction uses the one variable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L8-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L8-L61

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

theorem GlobalTheory.CompanionTheory.Loj.one_variable {f g : ℂ → ℂ} {ρ m M : ℝ} {d : ℕ} (hρ : 0 < ρ) (hm : 0 < m)
    (hf : ∀ z ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ f z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ g z)
    (hgm : ∀ z ∈ sphere (0 : ℂ) ρ, m ≤ ‖g z‖) (hfM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖f z‖ ≤ M)
    (hz : ∀ z ∈ closedBall (0 : ℂ) ρ, g z = 0 → f z = 0 ∧ analyticOrderAt g z ≤ d) :
    ‖f 0‖ ^ (d + 1) ≤ M ^ (d + 1) / m * ‖g 0‖ := by sorry
