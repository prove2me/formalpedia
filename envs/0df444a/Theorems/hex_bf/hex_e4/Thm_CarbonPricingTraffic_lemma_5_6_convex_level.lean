-- Prove2me | Theorems.hex_bf.hex_e4.Thm_CarbonPricingTraffic_lemma_5_6_convex_level
-- name    : CarbonPricingTraffic.lemma_5_6_convex_level
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:42.496836+00:00
-- url     : https://prove2.me/theorems/bfe42518-3101-5909-b5f4-9a1eef25d8ee
-- title:
--   Lemma 5.6 (proof): a convex set of equilibria meets the level $G=B$
-- statement:
--   Let $W$ be a convex subset of a real vector space $X$ (in the source, the set $WE(\lambda)$ of Wardrop equilibria, which is convex by Proposition 4.1), let $G:X\to\mathbb R$ be linear (the total externality for constant externality factors), and let $B\in\mathbb R$. If $y,z\in W$ satisfy
--   $$
--   G(y)\le B\le G(z),
--   $$
--   then there is $\theta\in[0,1]$ such that $x=\theta y+(1-\theta)z\in W$ and $G(x)=B$.
--
--   In the proof of Lemma 5.6 this step appears twice, at the endpoints $\underline\lambda$ and $\overline\lambda$ of the interval of market equilibrium prices. In each case one has equilibria with $G\le B$ and with $G\ge B$ at the same price, and this step gives an equilibrium $x$ with $G(x)=B$, so that $(\lambda,x)$ is a market equilibrium.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.6, p. 34 ('Since WE(λ) is convex (Proposition 4.1), and G is linear, there is x ∈ WE(λ) with G(x) = B')

import Mathlib

namespace CarbonPricingTraffic

/-- **Convexity step in the proof of Lemma 5.6** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, p. 34: "Since WE(λ) is convex (Proposition 4.1),
and G is linear, there is x ∈ WE(λ) with G(x) = B"). If `W` is convex, `G` is linear, and
`y, z ∈ W` satisfy `G(y) ≤ B ≤ G(z)`, then some convex combination `x ∈ W` of `y` and `z` has
`G(x) = B`. -/
theorem lemma_5_6_convex_level {X : Type} [AddCommGroup X] [Module ℝ X] (W : Set X)
    (hW : Convex ℝ W) (G : X →ₗ[ℝ] ℝ) (B : ℝ) (y z : X) (hy : y ∈ W) (hz : z ∈ W)
    (hyB : G y ≤ B) (hzB : B ≤ G z) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ • y + (1 - θ) • z ∈ W ∧ G (θ • y + (1 - θ) • z) = B := by sorry

end CarbonPricingTraffic
