-- Prove2me | Theorems.hex_d7.hex_af.Thm_CarbonPricingTraffic_section_5_3_market_flows_convex
-- name    : CarbonPricingTraffic.section_5_3_market_flows_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:14:31.852482+00:00
-- url     : https://prove2.me/theorems/d7af452b-d109-5f12-bdb1-08cde6d9d7ec
-- title:
--   Tradable credits: market equilibrium flows form a convex set with a common $\Phi$-value
-- statement:
--   Let the travel times $\tau$ have a convex potential $\Phi$, and let $(B,g)$ be a tradable credit scheme with $B\ge0$ credits and constant charges $g_{i,p}\ge0$. Call $x$ a market equilibrium flow if $(x,\lambda)$ is a market equilibrium for some price $\lambda\ge0$, i.e. $x\in\mathrm{WE}(\lambda)$, $G(x)\le B$ and $\lambda(G(x)-B)=0$. Then:
--
--   1. the set of market equilibrium flows is convex;
--   2. all market equilibrium flows have the same potential value $\Phi(x)$, namely the optimal value of $\min\{\Phi(y):y\in F,\ G(y)\le B\}$.
--
--   Lemma 5.6 shows that the market equilibrium prices form a closed interval. This statement gives the corresponding structure on the flow side.
-- source:
--   Complement to Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, Lemma 5.6, p. 34

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Market equilibrium flows form a convex set** (complement to Lemma 5.6 of Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, p. 34,
which shows that the market equilibrium prices form an interval). Let `τ` have a convex potential
`Φ`, and let `(B, g)` be a tradable credit scheme with constant charges `g_{i,p} ≥ 0` and `B ≥ 0`.
Then the set of market equilibrium flows is convex, and all market equilibrium flows have the same
potential value `Φ`. -/
theorem section_5_3_market_flows_convex (N : Inst) (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ)
    (hg0 : ∀ ip, 0 ≤ g0 ip) (B : ℝ) (hB : 0 ≤ B) :
    Convex ℝ {x | ∃ t, N.IsMarketEquilibrium τ g0 B x t} ∧
      ∀ x y, (∃ t, N.IsMarketEquilibrium τ g0 B x t) →
        (∃ t, N.IsMarketEquilibrium τ g0 B y t) → Φ x = Φ y := by sorry

end CarbonPricingTraffic
