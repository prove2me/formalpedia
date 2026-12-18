-- Prove2me | Theorems.hex_d0.hex_45.Thm_CarbonPricingTraffic_section_5_3_prices_closed_interval
-- name    : CarbonPricingTraffic.section_5_3_prices_closed_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:42:45.366206+00:00
-- url     : https://prove2.me/theorems/d045cd81-5e4d-5316-bac0-bd6e87e5c39e
-- title:
--   Tradable credits: the market equilibrium prices form a nonempty closed interval (duality)
-- statement:
--   Let the travel times $\tau$ have a convex potential $\Phi$, and let $(B,g)$ be a feasible tradable credit scheme with $B\ge0$ credits and constant charges $g_{i,p}\ge0$. Then the set of market equilibrium prices
--   $$
--   \Lambda=\{\lambda\ge0:\ \exists x\in\mathrm{WE}(\lambda)\ \text{with}\ G(x)\le B,\ \lambda(G(x)-B)=0\}
--   $$
--   is
--
--   1. nonempty,
--   2. closed, and
--   3. convex.
--
--   Hence $\Lambda$ is a nonempty closed interval, of the form $[\underline\lambda,\overline\lambda]$ or $[\underline\lambda,\infty)$. This is the shape asserted by Lemma 5.6, here obtained by duality: $\Lambda$ is the set of maximizers of the concave dual function $\lambda\mapsto\min_{y\in F}\bigl(\Phi(y)+\lambda G(y)\bigr)-\lambda B$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.6, Section 5.3, p. 34 (closed-interval shape of the price set; alternative proof by duality)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **The market equilibrium prices form a closed interval** (Lemma 5.6 of Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, p. 34, shape
of the price set, obtained by duality). Let `τ` have a convex potential `Φ`, and let `(B, g)` be a
feasible tradable credit scheme with constant charges `g_{i,p} ≥ 0` and `B ≥ 0`. Then the set of
market equilibrium prices is a nonempty, closed and convex subset of `ℝ_{≥0}`. -/
theorem section_5_3_prices_closed_interval (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t}.Nonempty ∧
      IsClosed {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} ∧
      Convex ℝ {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} := by sorry

end CarbonPricingTraffic
