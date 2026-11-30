-- Prove2me | Theorems.hex_b1.hex_18.Thm_GlobalTheory_integral_tsum_cosetReps_eq_integral_fundamentalDomain
-- name    : GlobalTheory.integral_tsum_cosetReps_eq_integral_fundamentalDomain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:31.120857+00:00
-- url     : https://prove2.me/theorems/b118b648-8952-4629-86af-dc68117e44cd
-- title:
--   Global Theory: integral tsum coset Reps eq integral fundamental Domain
-- statement:
--   The Global Theory construction uses the integral tsum coset Reps eq integral fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingIntegralCosetRepresentatives.lean#L7-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingIntegralCosetRepresentatives.lean#L7-L89

import Mathlib
import Definitions.hex_e2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCosetRepresentatives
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
open GlobalTheory

theorem GlobalTheory.integral_tsum_cosetReps_eq_integral_fundamentalDomain :
    ∀ {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) [μ.IsMulLeftInvariant],
    (∀ g : G, Measurable (fun x => g * x)) →
    ∀ (Γ Q : Subgroup G), Countable Γ → Q ≤ Γ → ∀ (D₀ D : Set G),
    IsFundamentalDomain Γ D₀ μ → IsFundamentalDomain Q D μ →
    ∀ {ι : Type} [Countable ι] (γ : ι → G), (∀ i, γ i ∈ Γ) → (∀ δ ∈ Γ, ∃! i, δ * (γ i)⁻¹ ∈ Q) →
    ∀ f : G → ℂ, (∀ q ∈ Q, ∀ g, f (q * g) = f g) → IntegrableOn f D μ →
      ∫ g in D₀, ∑' i, f (γ i * g) ∂μ = ∫ g in D, f g ∂μ := by sorry
