-- Prove2me | Theorems.hex_88.hex_ae.Thm_CarbonPricingTraffic_theorem_5_3_unbounded_iff_min_budget
-- name    : CarbonPricingTraffic.theorem_5_3_unbounded_iff_min_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:18:19.304814+00:00
-- url     : https://prove2.me/theorems/88aeeede-0ff1-5de7-8c14-e7acb927e1eb
-- title:
--   Theorem 5.3 (proof): market prices are unbounded iff $B=B_{\min}$
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times and a feasible tradable credit scheme $(B,g)$ with integer charges $g_e\ge0$, so that some feasible flow $x$ has $G(x)=\sum_e g_ex_e\le B$. Then the set of market equilibrium prices is unbounded above if and only if
--
--   $$B=B_{\min}:=\min_{y\in F}G(y),$$
--
--   that is, if and only if $B\le G(y)$ for every feasible flow $y$.
--
--   In the proof of Theorem 5.3 this decides whether the upper end $\overline\lambda$ of the interval of market equilibrium prices is infinite. Integrality of the charges is the normalisation from the proof of Theorem 5.2, under which every equilibrium at a price above $\hat\lambda=\sum_e\tau_e(\sum_i d_i)$ attains $B_{\min}$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.3 (p. 35): 'the upper bound λ is infinite if and only if B = Bmin'

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Theorem 5.3, unbounded price interval** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.3, p. 35: "the upper bound is
infinite if and only if `B = B_min`"). For a feasible tradable credit scheme `(B, g)` with integer
charges `g_e` (the normalisation of the proof of Theorem 5.2), the set of market equilibrium prices
is unbounded above if and only if `B` is the minimum feasible budget, i.e. `B ≤ G(y)` for every
feasible flow `y`. -/
theorem theorem_5_3_unbounded_iff_min_budget (N : PANetwork) (hN : N.WellFormed)
    (hint : ∀ e, ∃ n : ℤ, N.ext e = n) (B : ℝ)
    (hfeas : ∃ x ∈ (N.toInst hN).feasible, N.Gx x ≤ B) :
    ¬ BddAbove {s : ℝ | (N.toInst hN).IsMarketEqPrice N.tau N.pathExt B s} ↔
      ∀ y ∈ (N.toInst hN).feasible, B ≤ N.Gx y := by sorry

end CarbonPricingTraffic
