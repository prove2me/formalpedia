-- Prove2me | Theorems.hex_59.hex_90.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_key
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:31.799246+00:00
-- url     : https://prove2.me/theorems/599001dc-903a-5800-b979-6c6ebad7ad55
-- title:
--   Rankin Selberg Torus Integrals: key
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L492-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L492-L578

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.key {ψ : AddChar F Circle} (hψ : IsStd ψ) {C₀ : ℂ}
    (h1 : ∀ G : F → ℂ, ∫ a : Fˣ, G a * mp a 1 ∂multHaar F = C₀ * ∫ t, G t ∂selfDualMeasure ψ)
    (h2 : ∀ f₁ ∈ schwartzBruhat F, ∀ f₃ ∈ schwartzBruhat F, ∀ (u₁ u₃ : Fˣ) (c : Fˣ →* ℂˣ), IsUnit1 c → ∀ s, Strip s →
      ∫ a : Fˣ, (∫ y, f₁ y * (ψ (-(y * a * (u₁⁻¹ : Fˣ))) : ℂ) ∂selfDualMeasure ψ) *
          (∫ y, f₃ y * (ψ (y * a * (u₃⁻¹ : Fˣ)) : ℂ) ∂selfDualMeasure ψ) * ((c a : ℂˣ) : ℂ) * mp a s ∂multHaar F =
        C₀ * gam ψ c⁻¹ (1 - s) * ∫ p : F × F, f₁ p.1 * f₃ p.2 * chF c⁻¹ (-s) (p.2 * (u₃⁻¹ : Fˣ) - p.1 * (u₁⁻¹ : Fˣ))
          ∂((selfDualMeasure ψ).prod (selfDualMeasure ψ)))
    (h4 : A4) {μ₁ μ₂ c : Fˣ →* ℂˣ} (hμ₁ : IsUnit1 μ₁) (hμ₂ : IsUnit1 μ₂) (hc : IsUnit1 c)
    {φ₁ φ₃ : (Fin 2 → F) → ℂ} (hφ₁ : SB φ₁) (hφ₃ : SB φ₃) {s : ℂ} (hs : Strip s) :
    Av (W2 ψ μ₁ μ₂ φ₁) (W2 ψ μ₁ μ₂ φ₃) c s 1 = C₀ ^ 3 * gam ψ c⁻¹ (1 - s) *
      ∫ p : (Fin 2 → F) × (Fin 2 → F), φ₁ p.1 * conj (φ₃ p.2) * Kr (μ₂ * μ₁⁻¹) c s p.1 ![0, 1] p.2 ∂((m2 ψ).prod (m2 ψ)) := by sorry
