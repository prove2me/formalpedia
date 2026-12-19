-- Prove2me | Theorems.hex_c6.hex_64.Thm_CarbonPricingTraffic_lemma_4_1_full_support_identity
-- name    : CarbonPricingTraffic.lemma_4_1_full_support_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:04:42.948863+00:00
-- url     : https://prove2.me/theorems/c66497c0-1c55-511c-b5ea-fcfe542da44f
-- title:
--   Exact emission–price identity for full-support equilibria (Lemma 4.1 without a potential)
-- statement:
--   Lemma 4.1 (p. 25) shows that, for travel times with a convex potential and one constant externality, raising the price never increases the total externality. This theorem gives an exact identity behind that inequality for equilibria that use every path, as happens on a fixed edge state in Section 5. The identity needs no potential and no monotonicity.
--
--   **Setting.** Let $\tau$ be an arbitrary travel-time function and $g_{i,p}$ a constant single externality with total externality $G(x)=\sum_{(i,p)}g_{i,p}x_{i,p}$. Let $x^1\in\mathrm{WE}(\lambda_1)$ and $x^2\in\mathrm{WE}(\lambda_2)$ be Wardrop equilibria for the priced costs $\tau_{i,p}+\lambda_k g_{i,p}$. Assume both use every path: $x^k_{i,p}>0$ for all $(i,p)$ and $k=1,2$.
--
--   **Statement.**
--
--   1. **Identity.**
--   $$(\lambda_2-\lambda_1)\bigl(G(x^2)-G(x^1)\bigr)=-\bigl\langle\tau(x^2)-\tau(x^1),\,x^2-x^1\bigr\rangle .$$
--   2. **Affine travel times.** If $\tau(x)=Ax+b$ for a matrix $A$ indexed by commodity–path pairs, which may be nonsymmetric and nonseparable, then
--   $$(\lambda_2-\lambda_1)\bigl(G(x^2)-G(x^1)\bigr)=-(x^2-x^1)^{\top}A\,(x^2-x^1).$$
--   In particular, if $A$ is positive semidefinite ($v^\top Av\ge0$ for all $v$) and $\lambda_1<\lambda_2$, then $G(x^2)\le G(x^1)$.
--
--   The identity measures exactly how much emission is saved per unit of price increase. The saving equals the "monotonicity residual" of the travel times along the change of flow. With strongly monotone travel times it is therefore strictly positive unless the flow does not move. For affine travel times on a fixed support it gives the slope of the emission curve as a quadratic form. This extends the parallel-network slope formula of Section 5 to nonseparable and asymmetric affine travel times, where no potential exists.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25 (total externality nonincreasing in the price); Section 5, pp. 28-30 (equilibria on a fixed edge state move affinely in the price)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Exact emission–price identity for equilibria using every path** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25, which
gives `G(x₂) ≤ G(x₁)` for `λ₁ < λ₂`; and Section 5, pp. 28–30, where on a fixed edge state the
equilibrium moves affinely in `λ`). Let `τ` be arbitrary, `g` a constant single externality, and let
`x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)` both use every path (`x_{k,i,p} > 0` for all `(i,p)`). Then
1. `(λ₂ − λ₁)(G(x₂) − G(x₁)) = −⟨τ(x₂) − τ(x₁), x₂ − x₁⟩`;
2. for affine travel times `τ(x) = A x + b`, this equals `−(x₂ − x₁)ᵀ A (x₂ − x₁)`; in particular,
   if `A` is positive semidefinite and `λ₁ < λ₂`, then `G(x₂) ≤ G(x₁)` — for every (possibly
   nonsymmetric, nonseparable) such `A`, without assuming a potential. -/
theorem lemma_4_1_full_support_identity (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ)
    (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow) (hx₁ : x₁ ∈ N.WE1 τ g0 l₁) (hx₂ : x₂ ∈ N.WE1 τ g0 l₂)
    (hp₁ : ∀ ip, 0 < x₁ ip) (hp₂ : ∀ ip, 0 < x₂ ip) :
    (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) = -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ∧
    ∀ (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ), (∀ x ip, τ x ip = ∑ jq, A ip jq * x jq + b ip) →
      (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) =
        -∑ ip, ∑ jq, A ip jq * (x₂ jq - x₁ jq) * (x₂ ip - x₁ ip) ∧
      ((∀ v : N.Flow, 0 ≤ ∑ ip, ∑ jq, A ip jq * v jq * v ip) → l₁ < l₂ →
        N.G1 g0 x₂ ≤ N.G1 g0 x₁) := by sorry

end CarbonPricingTraffic
