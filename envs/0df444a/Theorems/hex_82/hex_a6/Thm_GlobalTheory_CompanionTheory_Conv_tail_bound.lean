-- Prove2me | Theorems.hex_82.hex_a6.Thm_GlobalTheory_CompanionTheory_Conv_tail_bound
-- name    : GlobalTheory.CompanionTheory.Conv.tail_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:04.26483+00:00
-- url     : https://prove2.me/theorems/82a6e39a-3f6c-5657-86c6-6b69723d1dd5
-- title:
--   Conv: tail bound
-- statement:
--   The Conv construction uses the tail bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/DominatedConvergenceExhaustion.lean#L37-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/DominatedConvergenceExhaustion.lean#L37-L53

import Mathlib
import Definitions.hex_5d.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DominatedConvergenceExhaustion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conv

theorem GlobalTheory.CompanionTheory.Conv.tail_bound {α : Type} [MeasurableSpace α] {μ : Measure α} {S E0 : Set α}
    (hS : MeasurableSet S) (hSE : S ⊆ E0ᶜ) {L ρ Γ : α → ℝ} {a c : ℝ} (ha : 0 ≤ a)
    (hρm : AEStronglyMeasurable ρ μ) (hΓm : AEStronglyMeasurable Γ μ)
    (hρ : ∀ᵐ y ∂μ, 0 ≤ ρ y) (hΓ : ∀ᵐ y ∂μ, y ∉ E0 → |Γ y| ≤ a * L y)
    (hi : IntegrableOn (fun y => L y * ρ y) S μ) (hc : ∫ y in S, L y * ρ y ∂μ ≤ c) :
    IntegrableOn (fun y => Γ y * ρ y) S μ ∧ |∫ y in S, Γ y * ρ y ∂μ| ≤ a * c := by sorry
