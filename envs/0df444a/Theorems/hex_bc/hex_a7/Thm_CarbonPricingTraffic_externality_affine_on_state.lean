-- Prove2me | Theorems.hex_bc.hex_a7.Thm_CarbonPricingTraffic_externality_affine_on_state
-- name    : CarbonPricingTraffic.externality_affine_on_state
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:06:31.48881+00:00
-- url     : https://prove2.me/theorems/bca78e36-8c48-5aee-9a16-bdeb204c9e27
-- title:
--   $\lambda\mapsto G(x(\lambda))$ is affine on every state interval $\Lambda(\mathcal S)$
-- statement:
--   Let $G=(V,E)$ be a Section 5 network (separable, continuous, strictly increasing, piecewise affine travel times; edge charges $g_e\ge0$), and let $G(x)=\sum_e g_ex_e$ be the total externality. For an edge state $\mathcal S=(S,\ell)$ let $P(\mathcal S)$ be its polyhedron of triples $(x,\pi,\lambda)$ and $\Lambda(\mathcal S)=\{\lambda\ge0:\exists x,\pi,\ (x,\pi,\lambda)\in P(\mathcal S)\}$ its price set.
--
--   **Claim.** Let $\lambda_1,\lambda_2\in\Lambda(\mathcal S)$, $\theta\in[0,1]$, and let $x_1\in WE(\lambda_1)$, $x_2\in WE(\lambda_2)$ and $x\in WE(\theta\lambda_1+(1-\theta)\lambda_2)$ be arbitrary Wardrop equilibria. Then
--   $$
--   G(x)=\theta\,G(x_1)+(1-\theta)\,G(x_2).
--   $$
--
--   That is, $\lambda\mapsto G(x(\lambda))$ is well defined and affine on every state interval $\Lambda(\mathcal S)$. The binary search of Theorem 5.2 relies on this: inside one state interval, the price with $G(x(\lambda))=B$ is found by solving a linear equation.
--
--   **Formalization Note.** $P(\mathcal S)$ is `statePoly` and $\Lambda(\mathcal S)$ is `stateInterval`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 32 ('In particular, the total externality is also unique and affine in the interval [λ̲, λ̄]'); Lemma 5.4 and (14), p. 30

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly

namespace CarbonPricingTraffic

/-- The total externality is affine on a state interval (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 32: "there is an
affine function `x(λ)` for `λ ∈ [λ̲, λ̄]` such that `x(λ)` is a Wardrop equilibrium. In particular,
the total externality is also unique and affine in the interval"). For prices `λ₁, λ₂ ∈ Λ(S)`,
`θ ∈ [0,1]` and equilibria `x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)`, `x ∈ WE(θλ₁ + (1−θ)λ₂)`:
`G(x) = θ G(x₁) + (1−θ) G(x₂)`. -/
theorem externality_affine_on_state (N : PANetwork) (hN : N.WellFormed)
    (S : Finset (Fin N.nI × Fin N.nE)) (ℓ : Fin N.nE → Fin (N.K + 1)) (t₁ t₂ : ℝ)
    (h₁ : t₁ ∈ N.stateInterval hN S ℓ) (h₂ : t₂ ∈ N.stateInterval hN S ℓ) (θ : ℝ) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (x₁ x₂ x : N.PFlow) (hx₁ : x₁ ∈ N.WEq hN t₁) (hx₂ : x₂ ∈ N.WEq hN t₂)
    (hx : x ∈ N.WEq hN (θ * t₁ + (1 - θ) * t₂)) :
    N.Gx x = θ * N.Gx x₁ + (1 - θ) * N.Gx x₂ := by sorry

end CarbonPricingTraffic
