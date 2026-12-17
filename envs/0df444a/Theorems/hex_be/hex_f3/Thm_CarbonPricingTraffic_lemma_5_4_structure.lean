-- Prove2me | Theorems.hex_be.hex_f3.Thm_CarbonPricingTraffic_lemma_5_4_structure
-- name    : CarbonPricingTraffic.lemma_5_4_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:47:31.244505+00:00
-- url     : https://prove2.me/theorems/bef36860-44d3-5bc3-a995-8c71969c5f3e
-- title:
--   Lemma 5.4 (structural part) — $\Lambda(\mathcal S)$ is a closed interval and equilibria interpolate affinely on it
-- statement:
--   Let $G=(V,E)$ be a Section 5 network and let $\mathcal S=(S,\ell)$ be an edge state, with edge-state polyhedron $P(\mathcal S)$ and price set $\Lambda(\mathcal S)=\{\lambda\ge0\mid\exists(x,\pi):(x,\pi,\lambda)\in P(\mathcal S)\}$.
--
--   **Lemma 5.4 (structural part).** For every edge state $\mathcal S=(S,\ell)$:
--
--   1. For every $\lambda\in\Lambda(\mathcal S)$ there is $(x,\pi,\lambda)\in P(\mathcal S)$ with $x\in WE(\lambda)$.
--   2. If $\Lambda(\mathcal S)\neq\emptyset$, then $\Lambda(\mathcal S)$ is a closed interval. Its minimum $\underline\lambda=\min\Lambda(\mathcal S)$ is attained, and either $\Lambda(\mathcal S)=[\underline\lambda,\infty)$ or $\Lambda(\mathcal S)=[\underline\lambda,\overline\lambda]$ with $\overline\lambda=\max\Lambda(\mathcal S)$ attained.
--   3. If $(\underline x,\underline\pi,\underline\lambda),(\overline x,\overline\pi,\overline\lambda)\in P(\mathcal S)$ and $\theta\in[0,1]$, then
--   $$
--   \theta\,\underline x+(1-\theta)\,\overline x\in WE\bigl(\theta\underline\lambda+(1-\theta)\overline\lambda\bigr).
--   $$
--
--   Statement 3 is the affine interpolation (14): on $[\underline\lambda,\overline\lambda]$ the map $\lambda\mapsto x(\lambda)$, defined as the corresponding convex combination of $\underline x$ and $\overline x$, is a continuous affine curve of Wardrop equilibria. Together with Lemma 5.3, this yields the piecewise affine equilibrium curve of Theorem 5.1 and drives the binary search of Theorem 5.2.
--
--   **Formalization Note.** Lemma 5.4 in the source also asserts that $\underline\lambda$, $\overline\lambda$ and the corresponding equilibria can be computed in polynomial time by the linear program (LP$_{\mathcal S}$). That complexity claim is not part of this statement; only the structural claims and (14) are formalized.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 30, Lemma 5.4 and eq. (14)

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly

namespace CarbonPricingTraffic

/-- **Lemma 5.4, structural part** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Lemma 5.4 and eq. (14), p. 30). For every edge state
`S = (S, ℓ)`: every price in `Λ(S)` carries an equilibrium `x ∈ WE(λ)` with `(x, π, λ) ∈ P(S)`;
if `Λ(S)` is nonempty, it is a closed interval `[λ_min, λ_max]` or `[λ_min, ∞)` with both
endpoints attained; and convex combinations of points of `P(S)` are equilibria for the
corresponding convex combination of prices (the affine curve (14)). The polynomial-time
computability of the endpoints is not part of this statement. -/
theorem lemma_5_4_structure (N : PANetwork) (hN : N.WellFormed) (S : Finset (Fin N.nI × Fin N.nE))
    (ℓ : Fin N.nE → Fin (N.K + 1)) :
    (∀ t ∈ N.stateInterval hN S ℓ, ∃ x π, (x, π, t) ∈ N.statePoly hN S ℓ ∧ x ∈ N.WEq hN t) ∧
    ((N.stateInterval hN S ℓ).Nonempty →
      ∃ lo ∈ N.stateInterval hN S ℓ,
        N.stateInterval hN S ℓ = Set.Ici lo ∨
          ∃ hi ∈ N.stateInterval hN S ℓ, N.stateInterval hN S ℓ = Set.Icc lo hi) ∧
    (∀ (x₁ x₂ : N.PFlow) (π₁ π₂ : Fin N.nI → Fin N.nV → ℝ) (t₁ t₂ : ℝ),
      (x₁, π₁, t₁) ∈ N.statePoly hN S ℓ → (x₂, π₂, t₂) ∈ N.statePoly hN S ℓ →
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          θ • x₁ + (1 - θ) • x₂ ∈ N.WEq hN (θ * t₁ + (1 - θ) * t₂)) := by sorry

end CarbonPricingTraffic
