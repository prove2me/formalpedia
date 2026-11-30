-- Prove2me | Theorems.hex_b2.hex_5e.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_core
-- name    : PositivityTheory.Rg.Sw.AbsSt.Vac.core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:14:17.352188+00:00
-- url     : https://prove2.me/theorems/b25e28c9-0169-5663-9578-fc49e1a78959
-- title:
--   Vac: core
-- statement:
--   The Vac construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean#L158-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean#L158-L212

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_58.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (hDS : DslopeFam) (Γ : Subgroup G)
  (Λ : Set ((G → ℂ) → ℂ)) (T : (G → ℂ) → G → ℂ) (I1 : G → ℂ) (s₀ : ℂ) (B : Set ℂ) (hB : IsOpen B) (hs : s₀ ∈ B)
  (E : ℂ → G → ℂ) (cz : ℂ → ℂ) (k₀ : ℕ) (d1 : ℂ → ℂ)
include hB hs

theorem PositivityTheory.Rg.Sw.AbsSt.Vac.core (hDS : DslopeFam) (hcz : Continuous cz) (hcz0 : cz 0 ≠ 0) (hd1 : ContinuousAt d1 s₀)
    (hΛlin : ∀ l ∈ Λ, ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) →
      (∀ γ ∈ Γ, ∀ g, F' (γ * g) = F' g) → l (a • F + F') = a * l F + l F')
    (hΛcont : ∀ l ∈ Λ, ∀ F : ℂ → G → ℂ, ContinuousOn (fun y : ℂ × G => F y.1 y.2) (B ×ˢ univ) →
      (∀ g, DifferentiableOn ℂ (F · g) B) → (∀ z ∈ B, ∀ γ ∈ Γ, ∀ g, F z (γ * g) = F z g) → ContinuousAt (fun z => l (F z)) s₀)
    (hΛloc : ∀ l ∈ Λ, ∃ H : ℂ → ℂ, ContinuousAt H s₀ ∧ H s₀ = l I1 ∧
      ∀ᶠ z in 𝓝[≠] s₀, l (E z) = (z - s₀) ^ k₀ * d1 z * H z)
    (hTsing : ∀ F, Continuous F → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) → (∀ l ∈ Λ, l F = 0) → ∀ g, T F g = 0)
    (hTlin : ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → ∀ g, T (fun x => a * F x + F' x) g = a * T F g + T F' g)
    (hI1c : Continuous I1) (hI1i : ∀ γ ∈ Γ, ∀ g, I1 (γ * g) = I1 g) (hTI : ∀ g, T I1 g = cz 0 * I1 g)
    (hTcont : ∀ F : ℂ → G → ℂ, ContinuousOn (fun y : ℂ × G => F y.1 y.2) (B ×ˢ univ) → (∀ g, DifferentiableOn ℂ (F · g) B) →
      ∀ g, ContinuousOn (fun z => T (F z) g) B)
    (hEc : ContinuousOn (fun y : ℂ × G => E y.1 y.2) (B ×ˢ univ)) (hEh : ∀ g, DifferentiableOn ℂ (E · g) B)
    (hEi : ∀ z ∈ B, ∀ γ ∈ Γ, ∀ g, E z (γ * g) = E z g)
    (hTE : ∀ z ∈ B, ∀ g, T (E z) g = cz (z - s₀) * E z g) :
    ∃ Ek : ℂ → G → ℂ, ContinuousOn (fun y : ℂ × G => Ek y.1 y.2) (B ×ˢ univ) ∧ (∀ g, DifferentiableOn ℂ (Ek · g) B) ∧
      (∀ z ∈ B, ∀ g, E z g = (z - s₀) ^ k₀ * Ek z g) ∧ ∀ g, Ek s₀ g = d1 s₀ * I1 g := by sorry
