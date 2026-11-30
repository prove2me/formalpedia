-- Prove2me | Theorems.hex_4c.hex_45.Thm_GlobalTheory_CompanionTheory_Conv_tendsto_integral_of_exhaustion
-- name    : GlobalTheory.CompanionTheory.Conv.tendsto_integral_of_exhaustion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:18.073495+00:00
-- url     : https://prove2.me/theorems/4c4537c2-4f03-4e55-9203-99c211843779
-- title:
--   Conv: tendsto integral of exhaustion
-- statement:
--   The Conv construction uses the tendsto integral of exhaustion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/DominatedConvergenceExhaustion.lean#L55-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/DominatedConvergenceExhaustion.lean#L55-L179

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

theorem GlobalTheory.CompanionTheory.Conv.tendsto_integral_of_exhaustion {α : Type} [MeasurableSpace α] (μ : Measure α)
    (l : Filter ℝ) [l.NeBot] [l.IsCountablyGenerated] (E : ℕ → Set α) (L : α → ℝ)
    (ρ Γ : ℝ → α → ℝ) (ρ0 Γ0 : α → ℝ) (a : ℝ) (b : ℕ → ℝ)
    (hEm : ∀ n, MeasurableSet (E n)) (hmono : Monotone E) (hfin : ∀ n, μ (E n) < ⊤)
    (hcov : ∀ᵐ y ∂μ, ∃ n, y ∈ E n) (hL : ∀ᵐ y ∂μ, 0 ≤ L y) (ha : 0 ≤ a)
    (hb : Tendsto b atTop (𝓝 0))
    (hρ : ∀ n, TendstoUniformlyOn ρ ρ0 l (E n)) (hΓ : ∀ n, TendstoUniformlyOn Γ Γ0 l (E n))
    (hM : ∀ n, ∃ M : ℝ, ∀ y ∈ E n, |ρ0 y| ≤ M ∧ |Γ0 y| ≤ M)
    (hev : ∀ᶠ t in l, AEStronglyMeasurable (ρ t) μ ∧ AEStronglyMeasurable (Γ t) μ ∧
      (∀ᵐ y ∂μ, 0 ≤ ρ t y) ∧ (∀ᵐ y ∂μ, y ∉ E 0 → |Γ t y| ≤ a * L y) ∧
      ∀ n, IntegrableOn (fun y => L y * ρ t y) (E n)ᶜ μ ∧ ∫ y in (E n)ᶜ, L y * ρ t y ∂μ ≤ b n) :
    Integrable (fun y => Γ0 y * ρ0 y) μ ∧ (∀ᶠ t in l, Integrable (fun y => Γ t y * ρ t y) μ) ∧
      Tendsto (fun t => ∫ y, Γ t y * ρ t y ∂μ) l (𝓝 (∫ y, Γ0 y * ρ0 y ∂μ)) := by sorry
