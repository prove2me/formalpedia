-- Prove2me | Theorems.hex_77.hex_f8.Thm_AuctionsExperiments_lemma_A_3
-- name    : AuctionsExperiments.lemma_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:45.964483+00:00
-- url     : https://prove2.me/theorems/77f8fbed-9452-5da6-b6e5-05b5839a000b
-- title:
--   Lemma A.3 — affiliation transfers a positive set difference μ_θ(H) − μ_θ(L) to higher states
-- statement:
--   Let $X\subseteq\mathbb R^d$ be measurable and let $(\theta,x)$ be affiliated with joint density $g(\theta,x)$ (with respect to $d\theta\otimes\nu$, $\nu$ σ-finite on $\mathbb R^d$, $g=0$ for $x\notin X$) and conditional measures $\mu_\theta=g(\theta,\cdot)\,d\nu/\int g(\theta,\cdot)\,d\nu$. If measurable $H,L\subseteq X$ satisfy $H\ge L$ (every $h\in H$ dominates every $\ell\in L$ coordinatewise), then $\mu_\theta(H)-\mu_\theta(L)>0$ implies $\mu_{\theta'}(H)-\mu_{\theta'}(L)\ge0$ for every $\theta'>\theta$. The states considered are those at which the conditional measure is defined ($0<\int g(\theta,\cdot)\,d\nu<\infty$).
--
--   Differences from the source:
--   - reading: “joint density g(θ, x)” (reference measure unspecified) → density with respect to dθ ⊗ ν for an arbitrary σ-finite ν on ℝ^d (Lebesgue included); reason: the paper applies the lemma to (ξ, b_ξ(v)), whose law need not have a Lebesgue density; the proof is unchanged
--   - encoding: conditional measures μ_θ ∈ Δ(X), θ, θ′ ∈ Θ → μ_θ = condMeasure ν g θ, and θ, θ′ restricted to 0 < ∫ g(θ, ·) dν < ∞; reason: the conditional measure is a probability measure exactly there (the paper divides by the marginal g(θ))
--   - encoding: H, L ⊆ X → H, L measurable subsets of X; reason: μ_θ(H) is only meaningful for measurable sets
--   - encoding: (θ, x) affiliated → g(θ, x) g(θ′, x′) ≤ g(max θ θ′, x ⊔ x′) g(min θ θ′, x ⊓ x′) for all θ, θ′, x, x′; reason: the MTP₂ definition of affiliation for a density
-- source:
--   arXiv:2609.21168v1, Lemma A.3, p. 38

import Mathlib
import Definitions.hex_56.hex_0e.Def_AuctionsExperiments_Affiliation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Lemma A.3 (arXiv:2609.21168v1, p. 38). Let `X ⊆ ℝ^d` be measurable and let `(θ, x)` be
affiliated with joint density `g(θ, x)` (with respect to `dθ ⊗ ν`, `ν` σ-finite on `ℝ^d`,
`g` vanishing for `x ∉ X`) and conditional measures `μ_θ ∈ Δ(X)`. If `H, L ⊆ X` satisfy `H ≥ L`
(every `h ∈ H` dominates every `ℓ ∈ L`), then `μ_θ(H) − μ_θ(L) > 0` implies
`μ_θ'(H) − μ_θ'(L) ≥ 0` for all `θ' > θ`. (States are those at which the conditional measure is
defined: `0 < ∫ g(θ, x) dν(x) < ∞`.) -/
theorem lemma_A_3 (d : ℕ) (X : Set (Fin d → ℝ)) (hX : MeasurableSet X)
    (ν : Measure (Fin d → ℝ)) [SigmaFinite ν] (g : ℝ → (Fin d → ℝ) → ℝ≥0∞)
    (hg : Measurable (fun z : ℝ × (Fin d → ℝ) => g z.1 z.2))
    (hgX : ∀ (θ : ℝ) (x : Fin d → ℝ), x ∉ X → g θ x = 0)
    (haff : ∀ (θ θ' : ℝ) (x x' : Fin d → ℝ),
      g θ x * g θ' x' ≤ g (max θ θ') (x ⊔ x') * g (min θ θ') (x ⊓ x'))
    (H L : Set (Fin d → ℝ)) (hH : MeasurableSet H) (hL : MeasurableSet L) (hHX : H ⊆ X)
    (hLX : L ⊆ X) (hHL : ∀ h ∈ H, ∀ l ∈ L, l ≤ h) (θ : ℝ)
    (hθ : 0 < ∫⁻ x, g θ x ∂ν ∧ ∫⁻ x, g θ x ∂ν < ⊤)
    (hpos : 0 < (condMeasure ν g θ H).toReal - (condMeasure ν g θ L).toReal) :
    ∀ θ' : ℝ, θ < θ' → 0 < ∫⁻ x, g θ' x ∂ν → ∫⁻ x, g θ' x ∂ν < ⊤ →
      0 ≤ (condMeasure ν g θ' H).toReal - (condMeasure ν g θ' L).toReal := by sorry

end AuctionsExperiments
