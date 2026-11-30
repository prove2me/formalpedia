-- Prove2me | Theorems.hex_8b.hex_4a.Thm_GlobalTheory_CompanionTheory_Metric_Rigid_analyticAt_of_comp_immersion
-- name    : GlobalTheory.CompanionTheory.Metric.Rigid.analyticAt_of_comp_immersion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:46.089151+00:00
-- url     : https://prove2.me/theorems/8b4a35e3-3d8a-4da0-8911-3547d30f0c21
-- title:
--   Rigid: analytic At of comp immersion
-- statement:
--   The Rigid construction uses the analytic At of comp immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticOfImmersionComposition.lean#L6-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticOfImmersionComposition.lean#L6-L40

import Mathlib
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_d2.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOfImmersionComposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric GlobalTheory.CompanionTheory.Metric.Rigid

theorem GlobalTheory.CompanionTheory.Metric.Rigid.analyticAt_of_comp_immersion {e : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (F : (Fin e → ℂ) → Fin e → ℂ) (ψ : (Fin e → ℂ) → V)
    (H : (Fin e → ℂ) → V) (y₀ : Fin e → ℂ) (hψ : AnalyticAt ℂ ψ (F y₀))
    (hker : (fderiv ℂ ψ (F y₀)).ker = ⊥) (hH : AnalyticAt ℂ H y₀) (hF : ContinuousAt F y₀)
    (hEq : ∀ᶠ y in nhds y₀, ψ (F y) = H y) : AnalyticAt ℂ F y₀ := by sorry
