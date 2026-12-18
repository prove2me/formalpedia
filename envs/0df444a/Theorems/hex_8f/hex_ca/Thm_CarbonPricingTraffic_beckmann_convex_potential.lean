-- Prove2me | Theorems.hex_8f.hex_ca.Thm_CarbonPricingTraffic_beckmann_convex_potential
-- name    : CarbonPricingTraffic.beckmann_convex_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:46:17.025815+00:00
-- url     : https://prove2.me/theorems/8fca00db-3bbc-5807-b3b7-a961a4ea559a
-- title:
--   The Beckmann potential $\sum_e\int_0^{x_e}\tau_e$ is a convex potential of $\tau$
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with commodities $I$ and simple $s_i$–$t_i$ paths $P_i$. Its edge travel times $\tau_e$ are continuous and strictly increasing on $[0,\infty)$ and piecewise affine as in (10). The separable path travel times are $\tau_{i,p}(x)=\sum_{e\in p}\tau_e(x_e)$, where $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$ is the load of edge $e$. Define the Beckmann–McGuire–Winsten potential on path flows $x\in\mathbb R^{P}$ by
--   $$
--   \Phi(x)=\sum_{e\in E}\int_0^{x_e}\tau_e(z)\,\mathrm dz .
--   $$
--
--   **Claim.** $\Phi$ is a convex potential of $\tau$ in the sense of Definition 4.1:
--
--   1. $\Phi$ is differentiable on the orthant $\mathbb R^P_{\ge0}$, and at every feasible flow $x$ its partial derivatives are the path travel times,
--   $$
--   \frac{\partial\Phi}{\partial x_{i,p}}(x)=\tau_{i,p}(x);
--   $$
--   2. $\Phi$ is convex on $\mathbb R^P_{\ge0}$.
--
--   This is the potential used in the proof of Lemma 5.2. With it, the general results of Sections 3 and 4 that assume a convex potential apply to Section 5 networks: for example Proposition 4.1 (equilibria are exactly the minimizers of $\Phi$ plus the price term) and Lemma 5.6 (market equilibrium prices form an interval).
--
--   **Formalization Note.** The derivative is the derivative within the orthant `Set.Ici 0`, as in `HasPotentialOn`. The travel time `travelCost e` is defined on all of $\mathbb R$; for loads below the first breakpoint it is the first affine piece.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.2, p. 27 (BMW potential Φ(x) = Σ_e ∫_0^{x_e} c_e(t) dt); Definition 4.1 and Proposition 4.1 (convex potentials)

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- The Beckmann–McGuire–Winsten potential of a Section 5 network (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.2, p. 27:
`Φ(x) = ∑_{e ∈ E} ∫_0^{x_e} c_e(t) dt`, here with the travel times `τ_e = c^0_e`). It is a convex
potential (Definition 4.1) of the separable path travel times `τ`. -/
theorem beckmann_convex_potential (N : PANetwork) (hN : N.WellFormed) :
    IsConvexPotential (N.toInst hN).feasible
      (fun x => ∑ e, ∫ z in (0 : ℝ)..(N.load x e), N.travelCost e z) N.tau := by sorry

end CarbonPricingTraffic
