-- Prove2me | Theorems.hex_be.hex_8a.Thm_GlobalTheory_T_analytic_doubling_map_local_inverse
-- name    : GlobalTheory.T.analytic_doubling_map_local_inverse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:11:11.413855+00:00
-- url     : https://prove2.me/theorems/be8a8e7d-a58e-4221-8990-db3d47c0b4e0
-- title:
--   T: analytic doubling map local inverse
-- statement:
--   The T construction uses the analytic doubling map local inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticDoublingMapLocalInverseStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticDoublingMapLocalInverseStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9e.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticDoublingMapLocalInverse
import Mathlib
import Definitions.hex_ce.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticDoublingMapLocalInverseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.analytic_doubling_map_local_inverse : ∀ {B V : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (b₀ : B) (d : B × V → V), AnalyticAt ℂ d (b₀, 0) → d (b₀, 0) = 0 → HasFDerivAt d ((2 : ℂ) • ContinuousLinearMap.snd ℂ B V) (b₀, 0) → ∃ h : B × V → V, AnalyticAt ℂ h (b₀, 0) ∧ h (b₀, 0) = 0 ∧ (∀ᶠ p : B × V in 𝓝 (b₀, 0), d (p.1, h p) = p.2) ∧ (∀ᶠ p : B × V in 𝓝 (b₀, 0), h (p.1, d p) = p.2) := by sorry
