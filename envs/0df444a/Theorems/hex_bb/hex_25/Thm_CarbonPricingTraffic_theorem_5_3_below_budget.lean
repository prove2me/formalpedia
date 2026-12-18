-- Prove2me | Theorems.hex_bb.hex_25.Thm_CarbonPricingTraffic_theorem_5_3_below_budget
-- name    : CarbonPricingTraffic.theorem_5_3_below_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:18:37.064286+00:00
-- url     : https://prove2.me/theorems/bb25deb6-8abf-532a-aee0-774305bc2d61
-- title:
--   Theorem 5.3 (proof): if $G(x(\underline\lambda))<B$, the only market equilibrium price is $0$
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times and a tradable credit scheme $(B,g)$ with $B\ge0$ and constant charges $g_e\ge0$, so that $G(x)=\sum_e g_ex_e$. Let
--
--   $$\underline\lambda=\min\{\lambda\ge0 : G(x)\le B \text{ for some } x\in WE(\lambda)\},$$
--
--   and suppose some $x\in WE(\underline\lambda)$ satisfies $G(x)<B$. Then $\underline\lambda=0$, and $0$ is the only market equilibrium price: the set of prices $\lambda$ for which some $(x,\lambda)$ is a market equilibrium ($x\in WE(\lambda)$, $G(x)\le B$, $\lambda\,(G(x)-B)=0$) equals $\{0\}$.
--
--   In the proof of Theorem 5.3 this is the case in which both endpoints $\underline\lambda$ and $\overline\lambda$ of the interval of Lemma 5.6 vanish, so no further computation is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.3 (p. 35): 'If G(x) < B, then both λ and the upper bound λ of the desired interval are zero'; uses Claim 5.1 and Lemma 4.1 (p. 34)

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Theorem 5.3, the case `G(x(λ_low)) < B`** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.3, p. 35). Let `B ≥ 0`, let
`λ_low` be the minimal price `λ ≥ 0` with an equilibrium respecting `B`, and suppose some
equilibrium `x ∈ WE(λ_low)` has `G(x) < B`. Then `λ_low = 0` and `0` is the only market
equilibrium price of the tradable credit scheme `(B, g)`: both ends of the interval of Lemma 5.6
are zero. -/
theorem theorem_5_3_below_budget (N : PANetwork) (hN : N.WellFormed) (B q : ℝ) (hB : 0 ≤ B)
    (hq : IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} q) (x : N.PFlow)
    (hx : x ∈ N.WEq hN q) (hGx : N.Gx x < B) :
    q = 0 ∧ {s : ℝ | (N.toInst hN).IsMarketEqPrice N.tau N.pathExt B s} = {0} := by sorry

end CarbonPricingTraffic
