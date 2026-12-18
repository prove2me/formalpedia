-- Prove2me | Theorems.hex_ab.hex_b0.Thm_CarbonPricingTraffic_theorem_5_1_constant_tail_rational
-- name    : CarbonPricingTraffic.theorem_5_1_constant_tail_rational
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:37:10.948553+00:00
-- url     : https://prove2.me/theorems/abb0792f-75dd-58d2-a1e5-8f0fc927a14a
-- title:
--   Theorem 5.1 (proof): equilibria persist above $\lambda_{\max}$ for rational charges
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times $\tau_e$, total demand $D=\sum_i d_i$, and constant externality factors $g_e\ge0$. Let $Q\ge1$ be a natural number with $Qg_e\in\mathbb Z$ for every edge $e$, for instance the product of the denominators of the rational $g_e$. If
--
--   $$\lambda_0>Q\sum_{e\in E}\tau_e(D)$$
--
--   and $x\in WE(\lambda_0)$, then $x\in WE(\lambda)$ for every $\lambda\ge\lambda_0$.
--
--   In the proof of Theorem 5.1, this is why the computed equilibrium curve can be taken constant, $x(\lambda)=x(\lambda_{\max})$, on $[\lambda_{\max},\infty)$ with $\lambda_{\max}=Q\sum_e\tau_e(D)+1$. Beyond that price only paths of minimal externality are used, and raising the price adds the same amount to every such path of a commodity.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1 (p. 30): 'any equilibrium at λmax remains an equilibrium for all larger prices'

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Theorem 5.1, the constant tail for rational charges** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1, p. 30: "any
equilibrium at `λ_max` remains an equilibrium for all larger prices", with
`λ_max = Q · ∑_e τ_e(D) + 1` and `Q` the product of the denominators of the `g_e`). Let `Q ≥ 1` be a
natural number with `Q g_e ∈ ℤ` for every edge and `D = ∑_i d_i`. If
`λ₀ > Q ∑_e τ_e(D)` and `x ∈ WE(λ₀)`, then `x ∈ WE(λ)` for every `λ ≥ λ₀`. -/
theorem theorem_5_1_constant_tail_rational (N : PANetwork) (hN : N.WellFormed) (Q : ℕ)
    (hQ : 0 < Q) (hint : ∀ e, ∃ n : ℤ, (Q : ℝ) * N.ext e = n) (t₀ : ℝ)
    (ht₀ : (Q : ℝ) * ∑ e, N.travelCost e (∑ i, N.dem i) < t₀) (x : N.PFlow)
    (hx : x ∈ N.WEq hN t₀) (t : ℝ) (ht : t₀ ≤ t) : x ∈ N.WEq hN t := by sorry

end CarbonPricingTraffic
