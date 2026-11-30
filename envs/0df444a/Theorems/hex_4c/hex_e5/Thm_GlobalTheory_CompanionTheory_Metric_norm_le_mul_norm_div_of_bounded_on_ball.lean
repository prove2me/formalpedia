-- Prove2me | Theorems.hex_4c.hex_e5.Thm_GlobalTheory_CompanionTheory_Metric_norm_le_mul_norm_div_of_bounded_on_ball
-- name    : GlobalTheory.CompanionTheory.Metric.norm_le_mul_norm_div_of_bounded_on_ball
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:19:32.47991+00:00
-- url     : https://prove2.me/theorems/4ce57c6d-6a95-4785-8b86-f202a3861867
-- title:
--   Metric: norm le mul norm div of bounded on ball
-- statement:
--   The Metric construction uses the norm le mul norm div of bounded on ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticGroupLawBoundedCommutator.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticGroupLawBoundedCommutator.lean#L6-L17

import Mathlib
import Definitions.hex_44.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticGroupLawBoundedCommutator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric

theorem GlobalTheory.CompanionTheory.Metric.norm_le_mul_norm_div_of_bounded_on_ball {V W : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {ψ : V → W} {R M : ℝ}
    (hd : DifferentiableOn ℂ ψ (ball (0 : V) R)) (h0 : ψ 0 = 0)
    (hM : ∀ x ∈ ball (0 : V) R, ‖ψ x‖ ≤ M) {x : V} (hx : x ∈ ball (0 : V) R) :
    ‖ψ x‖ ≤ M * ‖x‖ / R := by sorry
