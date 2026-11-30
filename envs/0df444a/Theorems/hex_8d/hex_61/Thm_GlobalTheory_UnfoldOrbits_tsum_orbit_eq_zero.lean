-- Prove2me | Theorems.hex_8d.hex_61.Thm_GlobalTheory_UnfoldOrbits_tsum_orbit_eq_zero
-- name    : GlobalTheory.UnfoldOrbits.tsum_orbit_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:50:17.515945+00:00
-- url     : https://prove2.me/theorems/8d612eea-5963-5ae3-815a-e9953260ca6a
-- title:
--   Unfold Orbits: tsum orbit eq zero
-- statement:
--   The Unfold Orbits construction uses the tsum orbit eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldIntegralFundamentalDomain.lean#L30-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldIntegralFundamentalDomain.lean#L30-L125

import Mathlib
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.UnfoldOrbits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.UnfoldOrbits.tsum_orbit_eq_zero (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    (𝓕 : Set G) {Q : Type} [Countable Q]
    (act : Q → Γ → Q) (T : Q → G → ℂ) (f : G → ℂ)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (h1 : ∀ q, act q 1 = q)
    (hm : ∀ q a b, act (act q a) b = act q (a * b))
    (hT : ∀ q (δ : Γ) x, T q ((δ : G) * x) = T (act q δ) x) (hTm : ∀ q, AEStronglyMeasurable (T q) μ)
    (hf : ∀ δ ∈ Γ, ∀ x, f (δ * x) = f x) (hfm : AEStronglyMeasurable f μ)
    (hfin : ∫⁻ x in 𝓕, ‖f x‖ₑ * ∑' q, ‖T q x‖ₑ ∂μ ≠ ⊤)
    (hvan : ∀ q (S : Subgroup G), (∀ g, g ∈ S ↔ ∃ hg : g ∈ Γ, act q ⟨g, hg⟩ = q) →
      ∀ D : Set G, IsFundamentalDomain S D μ →
      IntegrableOn (fun x => f x * T q x) D μ → ∫ x in D, f x * T q x ∂μ = 0)
    (q₀ : Q) :
    ∑' q : ({q | ∃ γ, act q₀ γ = q} : Set Q), ∫ x in 𝓕, f x * T q x ∂μ = 0 := by sorry
