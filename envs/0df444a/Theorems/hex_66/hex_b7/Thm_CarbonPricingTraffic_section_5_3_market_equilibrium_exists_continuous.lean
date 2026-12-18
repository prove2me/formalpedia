-- Prove2me | Theorems.hex_66.hex_b7.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_exists_continuous
-- name    : CarbonPricingTraffic.section_5_3_market_equilibrium_exists_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:49:41.125831+00:00
-- url     : https://prove2.me/theorems/66b71163-2af0-53aa-892a-30ae6a3dffff
-- title:
--   Market equilibria exist for continuous travel times (Section 5.3)
-- statement:
--   Consider a tradable credit scheme $(B,g)$ with a single externality class: constant credit charges $g_{i,p}\ge0$, so that $G(x)=\sum_{(i,p)}g_{i,p}\,x_{i,p}$, and a budget $B$ that is feasible, i.e. some feasible flow $y$ satisfies $G(y)\le B$. Let the travel time function $\tau:F\to\mathbb R^{\mathcal P}$ be continuous on the set $F$ of feasible flows; **no potential function is assumed**. Write $\mathrm{WE}(\lambda)$ for the Wardrop equilibria with respect to $c^\lambda=\tau+\lambda g$.
--
--   Then a market equilibrium exists: there are a price $\lambda\ge0$ and a flow $x\in\mathrm{WE}(\lambda)$ with
--   $$
--   G(x)\le B\qquad\text{and}\qquad \lambda\,\bigl(G(x)-B\bigr)=0 .
--   $$
--
--   Lemma 5.6 characterizes the market equilibrium prices of Yang and Wang's tradable credit schemes when $\tau$ has a convex potential. This statement shows that a market equilibrium exists under continuity of $\tau$ alone. The convex potential is needed only for the interval structure of the set of market equilibrium prices.
--
--   **Formalization Note.** One externality class is `J = Unit` with constant factors `g0`, scalar prices, `WE1` and `G1`.
-- source:
--   Generalization of the existence part of Lemma 5.6 in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 (market equilibrium of a tradable credit scheme, after Yang and Wang [62]), pp. 33-34

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Existence of a market equilibrium for continuous travel times** (generalization of the
existence part of Lemma 5.6 in Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34). For a single externality class with
constant nonnegative credit charges `g0`, continuous travel times `τ` (no potential is assumed)
and a feasible budget `B` (some feasible flow `y` has `G(y) ≤ B`), there is a market equilibrium
`(x, λ)`: `λ ≥ 0`, `x ∈ WE(λ)`, `G(x) ≤ B` and `λ · (G(x) - B) = 0`. -/
theorem section_5_3_market_equilibrium_exists_continuous (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) (B : ℝ)
    (hB : ∃ y ∈ N.feasible, N.G1 g0 y ≤ B) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B ∧ t * (N.G1 g0 x - B) = 0 := by sorry

end CarbonPricingTraffic
