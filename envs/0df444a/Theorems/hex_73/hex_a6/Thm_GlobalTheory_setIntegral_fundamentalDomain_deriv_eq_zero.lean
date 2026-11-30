-- Prove2me | Theorems.hex_73.hex_a6.Thm_GlobalTheory_setIntegral_fundamentalDomain_deriv_eq_zero
-- name    : GlobalTheory.setIntegral_fundamentalDomain_deriv_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:37:01.195137+00:00
-- url     : https://prove2.me/theorems/73a678f0-f355-5a13-826e-6cd0493224bf
-- title:
--   Global Theory: set Integral fundamental Domain deriv eq zero
-- statement:
--   The Global Theory construction uses the set Integral fundamental Domain deriv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainLineDerivativeIntegral.lean#L17-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainLineDerivativeIntegral.lean#L17-L56

import Mathlib
import Definitions.hex_ae.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainLineDerivativeIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise

theorem GlobalTheory.setIntegral_fundamentalDomain_deriv_eq_zero : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (Γ : Subgroup G) [Countable Γ] (D : Set G),
    IsFundamentalDomain Γ D μ → ∀ (f f' : G → ℂ) (γ : ℝ → G) (b : G → ℝ), (∀ s t, γ (s + t) = γ s * γ t) →
    (∀ δ ∈ Γ, ∀ g, f (δ * g) = f g) → Continuous f → Continuous f' → IntegrableOn f D μ → IntegrableOn b D μ →
    (∀ g, HasDerivAt (fun s => f (g * γ s)) (f' g) 0) → (∀ g ∈ D, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖f' (g * γ t)‖ ≤ b g) →
    ∫ g in D, f' g ∂μ = 0 := by sorry
