-- Prove2me | Theorems.hex_ad.hex_0c.Thm_GlobalTheory_CompanionTheory_Metric_FamilyInverse_exists_analytic_family_inverse
-- name    : GlobalTheory.CompanionTheory.Metric.FamilyInverse.exists_analytic_family_inverse
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:30.357839+00:00
-- url     : https://prove2.me/theorems/ad0c27f0-3a88-4f5f-b21f-2a76398dea13
-- title:
--   Family Inverse: exists analytic family inverse
-- statement:
--   The Family Inverse construction uses the exists analytic family inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticDoublingMapLocalInverse.lean#L6-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticDoublingMapLocalInverse.lean#L6-L55

import Mathlib
import Definitions.hex_9e.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticDoublingMapLocalInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric GlobalTheory.CompanionTheory.Metric.FamilyInverse

theorem GlobalTheory.CompanionTheory.Metric.FamilyInverse.exists_analytic_family_inverse {B V : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [CompleteSpace B] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (b₀ : B) (d : B × V → V) (han : AnalyticAt ℂ d (b₀, 0)) (h0 : d (b₀, 0) = 0)
    (hd : HasFDerivAt d ((2 : ℂ) • ContinuousLinearMap.snd ℂ B V) (b₀, 0)) :
    ∃ h : B × V → V, AnalyticAt ℂ h (b₀, 0) ∧ h (b₀, 0) = 0 ∧
      (∀ᶠ p : B × V in 𝓝 (b₀, 0), d (p.1, h p) = p.2) ∧
      (∀ᶠ p : B × V in 𝓝 (b₀, 0), h (p.1, d p) = p.2) := by sorry
