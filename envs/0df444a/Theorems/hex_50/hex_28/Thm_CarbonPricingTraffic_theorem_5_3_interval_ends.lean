-- Prove2me | Theorems.hex_50.hex_28.Thm_CarbonPricingTraffic_theorem_5_3_interval_ends
-- name    : CarbonPricingTraffic.theorem_5_3_interval_ends
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:26:34.261055+00:00
-- url     : https://prove2.me/theorems/502821a1-bead-5858-918d-7bcec142116d
-- title:
--   Theorem 5.3 (proof): the ends of the market-price interval are where $G(x(\lambda))=B$
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times and a tradable credit scheme $(B,g)$ with $B\ge0$ and constant charges $g_e\ge0$, so that $G(x)=\sum_e g_ex_e$. A pair $(x,\lambda)$ is a market equilibrium if $x\in WE(\lambda)$, $G(x)\le B$ and $\lambda\,(G(x)-B)=0$.
--
--   1. **Lower end.** Let $\underline\lambda=\min\{\lambda\ge0:\exists x\in WE(\lambda),\ G(x)\le B\}$. If $\underline\lambda>0$, then every $x\in WE(\underline\lambda)$ satisfies $G(x)=B$.
--   2. **Upper end.** Let $\overline\lambda>0$ be the largest market equilibrium price. Then
--
--   $$\overline\lambda=\max\{\lambda\ge0:\exists x\in WE(\lambda),\ G(x)=B\},$$
--
--   and every $x\in WE(\lambda)$ with $\lambda>\overline\lambda$ satisfies $G(x)<B$.
--
--   In the proof of Theorem 5.3 this justifies computing the upper end of the interval of market equilibrium prices as the maximum price at which the equilibrium externality equals the budget, by the same binary search as in Theorem 5.2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.3 (p. 35): 'find λ as the maximum price λ with G(x(λ)) = B'; Lemma 5.6 (p. 34)

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Theorem 5.3, the endpoints of the price interval** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.3, p. 35: "find `λ̄` as
the maximum price `λ` with `G(x(λ)) = B`"). For a tradable credit scheme `(B, g)` with `B ≥ 0`:
1. if the minimal implementing price `λ_low` is positive, every equilibrium at `λ_low` has total
   externality exactly `B`;
2. if `λ_up > 0` is the largest market equilibrium price, then `λ_up` is the largest price `λ ≥ 0`
   at which some equilibrium has `G(x) = B`, and every equilibrium at a price `λ > λ_up` has
   `G(x) < B`. -/
theorem theorem_5_3_interval_ends (N : PANetwork) (hN : N.WellFormed) (B : ℝ) (hB : 0 ≤ B) :
    (∀ q : ℝ, IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} q → 0 < q →
      ∀ x ∈ N.WEq hN q, N.Gx x = B) ∧
    (∀ u : ℝ, IsGreatest {s : ℝ | (N.toInst hN).IsMarketEqPrice N.tau N.pathExt B s} u → 0 < u →
      IsGreatest {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x = B} u ∧
        ∀ t, u < t → ∀ x ∈ N.WEq hN t, N.Gx x < B) := by sorry

end CarbonPricingTraffic
