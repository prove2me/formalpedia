-- Prove2me | Theorems.hex_85.hex_a9.Thm_CarbonPricingTraffic_section_5_3_market_price_bound
-- name    : CarbonPricingTraffic.section_5_3_market_price_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:58:40.073934+00:00
-- url     : https://prove2.me/theorems/85a9e3cb-ab6c-59b6-8571-c1abfa678acf
-- title:
--   Price bound for market equilibria: $\sum_j\lambda_j(B_j-G_j(y))\le\langle\tau(x),y-x\rangle$
-- statement:
--   Let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$, and let $B\in\mathbb R^J$ be a budget vector. Let $\lambda\in\mathbb R^J_{\ge0}$ and $x\in\mathrm{WE}(\lambda)$ satisfy complementary slackness
--   $$
--   \lambda_j\,\bigl(G_j(x)-B_j\bigr)=0\qquad(j\in J),
--   $$
--   as a market equilibrium does. Then for every feasible flow $y\in F$:
--
--   1. the prices are bounded by the travel-time gap,
--   $$
--   \sum_{j\in J}\lambda_j\bigl(B_j-G_j(y)\bigr)\;\le\;\langle\tau(x),\,y-x\rangle ;
--   $$
--   2. if $y$ strictly respects $B$ ($G_j(y)<B_j$ for all $j$), then for every single class
--   $$
--   \lambda_j\bigl(B_j-G_j(y)\bigr)\le\langle\tau(x),y-x\rangle ,
--   $$
--   so that $\lambda_j\le\langle\tau(x),y-x\rangle/(B_j-G_j(y))$.
--
--   Market equilibrium prices are thus bounded by the travel-time savings that the flow could achieve by switching to a budget-respecting flow, divided by the budget slack. This is the market-equilibrium analogue of the price bound (4) in the proof of Theorem 3.3.
--
--   **Formalization Note.** Constant externalities are `Inst.constExt g0`; $\langle\tau(x),y-x\rangle$ is `∑ ip, τ x ip * (y ip - x ip)`. No continuity or potential is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 market equilibrium (p. 34) combined with Lemma 3.1 (p. 10) as in the price bound (4) of the proof of Theorem 3.3 (p. 13)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Price bound for market equilibria** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, p. 34, for the market equilibrium
of a tradable credit scheme with one market per externality class, using the variational
inequality of Lemma 3.1 as in the price bound (4) in the proof of Theorem 3.3, p. 13). Let the
externalities be constant, let `λ ≥ 0` and `x ∈ WE(λ)` satisfy complementary slackness
`λ_j (G_j(x) - B_j) = 0`, and let `y` be any feasible flow. Then
`∑_j λ_j (B_j - G_j(y)) ≤ ⟨τ(x), y - x⟩`. If `y` strictly respects `B`, then in particular
`λ_j (B_j - G_j(y)) ≤ ⟨τ(x), y - x⟩` for every class `j`. -/
theorem section_5_3_market_price_bound (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (B : J → ℝ) (price : J → ℝ)
    (hp : ∀ j, 0 ≤ price j) (x : N.Flow) (hx : x ∈ N.WE τ (Inst.constExt g0) price)
    (hslack : ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0)
    (y : N.Flow) (hy : y ∈ N.feasible) :
    ∑ j, price j * (B j - Inst.totalExt (Inst.constExt g0) j y) ≤
        ∑ ip, τ x ip * (y ip - x ip) ∧
      (N.StrictlyRespects (Inst.constExt g0) B y →
        ∀ j, price j * (B j - Inst.totalExt (Inst.constExt g0) j y) ≤
          ∑ ip, τ x ip * (y ip - x ip)) := by sorry

end CarbonPricingTraffic
