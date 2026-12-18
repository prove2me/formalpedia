-- Prove2me | Theorems.hex_75.hex_f4.Thm_CarbonPricingTraffic_section_5_3_market_prices_closed_general
-- name    : CarbonPricingTraffic.section_5_3_market_prices_closed_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:39:50.302624+00:00
-- url     : https://prove2.me/theorems/75f48969-8d5a-5a5f-bebf-9d3e6725f6d9
-- title:
--   Market-equilibrium prices form a closed set for continuous costs
-- statement:
--   Consider a tradable credit scheme $(B,g)$ with a single externality class. A pair $(x,\lambda)$ with $\lambda\ge0$ is a market equilibrium if
--   $$
--   x\in\mathrm{WE}(\lambda),\qquad G(x)\le B,\qquad \lambda\,(G(x)-B)=0,
--   $$
--   and $\lambda$ is then called a market-equilibrium price. If the travel times $\tau$ and the externality $g$ are continuous on $F$, the set of market-equilibrium prices is **closed**.
--
--   Lemma 5.6 shows more for constant externalities and travel times with a convex potential: there, the market-equilibrium prices form a closed interval. Closedness alone needs neither potentials nor constant externalities; it follows from compactness of $F$ and the closed graph of $\lambda\mapsto\mathrm{WE}(\lambda)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 (p. 34): definition of market equilibria and Lemma 5.6

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Market-equilibrium prices form a closed set for continuous costs** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, p. 34: market
equilibria `(x, λ)` of a tradable credit scheme `(B, g)` are pairs with `x ∈ WE(λ)`, `G(x) ≤ B` and
`λ (G(x) − B) = 0`; Lemma 5.6 shows that for constant `g` and `τ` with a convex potential the
market-equilibrium prices form a closed interval). For arbitrary travel times `τ` and externality
`g` continuous on `F` (one class), the set of market-equilibrium prices is closed. -/
theorem section_5_3_market_prices_closed_general (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g : N.Flow → N.Flow) (hg : ContinuousOn g N.feasible)
    (B : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      Inst.totalExt (fun (_ : Unit) => g) () x ≤ B ∧
        t * (Inst.totalExt (fun (_ : Unit) => g) () x - B) = 0} := by sorry

end CarbonPricingTraffic
