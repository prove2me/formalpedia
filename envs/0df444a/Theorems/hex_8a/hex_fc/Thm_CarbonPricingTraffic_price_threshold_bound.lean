-- Prove2me | Theorems.hex_8a.hex_fc.Thm_CarbonPricingTraffic_price_threshold_bound
-- name    : CarbonPricingTraffic.price_threshold_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:28:20.742068+00:00
-- url     : https://prove2.me/theorems/8afcd498-41cf-5559-89e5-e65f83c7f252
-- title:
--   Price bound $\hat\lambda=\sum_e\tau_e(\sum_i d_i)$ for integer charges
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with commodities $I$, demands $d_i>0$, simple $s_i$–$t_i$ paths $P_i$, edge travel times $\tau_e$ that are continuous, nonnegative and strictly increasing on $[0,\infty)$, edge charges $g_e\ge0$, and priced edge costs $c^\lambda_e(z)=\tau_e(z)+g_e\lambda$. The total externality of a path flow $x$ is $G(x)=\sum_{e\in E}g_e x_e$. Put
--   $$
--   \hat\lambda:=\sum_{e\in E}\tau_e\Big(\sum_{i\in I}d_i\Big).
--   $$
--
--   **Claim.** Assume every charge $g_e$ is an integer. Then for every price $\lambda>\hat\lambda$, every Wardrop equilibrium $x\in WE(\lambda)$ has the minimum total externality among feasible flows:
--   $$
--   G(x)\le G(y)\qquad\text{for every feasible flow } y\in F .
--   $$
--
--   Consequently every feasible budget $B$ is implemented by every price $\lambda\ge\hat\lambda+1$, so the minimal price lies in $[0,\hat\lambda+1]$. This is the initial search interval of the binary search in the proof of Theorem 5.2. The integrality assumption is the normalization made there: the charges are scaled by their common denominator, which does not change the implementing prices.
--
--   **Formalization Note.** $\tau_e$ is `travelCost e`, the charges are `ext e`, $G$ is `Gx`, and flows are path flows on simple paths. The claim is obtained from the threshold of Corollary 3.1.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 32 (scaling to integer g_e and 'By Corollary 3.1, any feasible budget is implementable, and the corresponding price is in the interval [0, λ̂+1] with λ̂ := Σ_e τ_e(Σ_i d_i)'); Corollary 3.1, p. 13

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- The explicit price bound used in the proof of Theorem 5.2 (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 32: "By
Corollary 3.1, any feasible budget is implementable, and the corresponding price is in the interval
`[0, λ̂ + 1]` with the polynomially computable `λ̂ := ∑_{e ∈ E} τ_e(∑_{i ∈ I} d_i)`", after scaling
the charges `g_e` to integers). If every charge `g_e` is an integer, then for every price
`λ > λ̂` every Wardrop equilibrium `x ∈ WE(λ)` has the minimum total externality over all feasible
flows. -/
theorem price_threshold_bound (N : PANetwork) (hN : N.WellFormed) (hint : ∀ e, ∃ n : ℤ, N.ext e = n)
    (t : ℝ) (ht : ∑ e, N.travelCost e (∑ i, N.dem i) < t) (x : N.PFlow) (hx : x ∈ N.WEq hN t)
    (y : N.PFlow) (hy : y ∈ (N.toInst hN).feasible) : N.Gx x ≤ N.Gx y := by sorry

end CarbonPricingTraffic
