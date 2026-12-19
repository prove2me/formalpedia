-- Prove2me | Theorems.hex_9b.hex_a5.Thm_CarbonPricingTraffic_section_4_3_multi_pollutant_nonconvex_prices
-- name    : CarbonPricingTraffic.section_4_3_multi_pollutant_nonconvex_prices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:05:15.991506+00:00
-- url     : https://prove2.me/theorems/9ba55f23-d6f4-5a5e-aaa5-3effad040ae0
-- title:
--   Several pollutants: the strictly implementing price set need not be convex
-- statement:
--   For a single pollutant, emissions fall as the price rises, so the strictly implementing prices form an interval. This example shows that with several pollutants the set of strictly implementing price vectors can fail to be convex, even along a line on which only one price varies. The reason is that pricing one pollutant can first push traffic onto, and later off, a route that is dirty in another pollutant.
--
--   Consider one commodity with demand $1$ and three parallel paths $A$, $M$, $C$ with travel times
--   $$
--   \tau_A(x) = x_A, \qquad \tau_M(x) = x_M + 1, \qquad \tau_C(x) = x_C + 2 .
--   $$
--   Pollutant $0$ is emitted at rates $2, 1, 0$ on $A, M, C$, and pollutant $1$ only on $M$, at rate $1$. Under a price vector $\lambda = (\lambda_0, \lambda_1)$ the path costs are
--   $$
--   c^\lambda_A = x_A + 2\lambda_0, \qquad c^\lambda_M = x_M + 1 + \lambda_0 + \lambda_1, \qquad c^\lambda_C = x_C + 2,
--   $$
--   and the emissions are $G_0(x) = 2x_A + x_M$ and $G_1(x) = x_M$. Take the budget $B = (2, 0)$, and let $S$ be the set of price vectors $\lambda \ge 0$ that strictly implement $B$, meaning every Wardrop equilibrium of $c^\lambda$ respects $B$ (Definition 2.2.4). Then:
--
--   1. The travel times are strictly monotone.
--   2. $(0,0) \in S$ and $(3,0) \in S$.
--   3. $(3/2, 0) \notin S$: the flow $(x_A, x_M, x_C) = (0, 1/4, 3/4)$ is a Wardrop equilibrium at this price, and it emits $G_1 = 1/4 > 0$.
--   4. Consequently $S$ is not convex.
--
--   As the price $\lambda_0$ of pollutant $0$ rises from $0$ to $3$, traffic moves from $A$ through $M$ to $C$. The emissions $G_1$ of the unpriced pollutant therefore rise from $0$ to a positive value and fall back to $0$. Together with [section_4_3_multi_pollutant_not_upward_closed](p2m:theorem/0f978f56-76bc-5134-90c0-63e7ba22b3dd), this shows that the interval structure of the single-pollutant implementing prices (Section 4.3, Lemma 4.1) has no convex or monotone analogue for several pollutants. The closedness and the existence of a cheapest weighted price vector, [claim_5_1_multi_pollutant_minimal_weighted_price](p2m:theorem/138d27bf-ac98-595f-a03c-cba627dea914), do survive.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: "Pricing multiple pollutants" (Section 1, p. 4); Definition 2.2.4 (p. 9); Section 4.3 and Lemma 4.1 (p. 25, single-pollutant monotonicity). Example: three paths, two pollutants, non-convex implementing price set.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Several pollutants: the strictly implementing price set need not be convex** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: pricing
multiple pollutants, Section 1, p. 4; strict implementability, Definition 2.2.4, p. 9; monotonicity
in the price, Section 4.3 and Lemma 4.1, p. 25, which for one pollutant makes the implementing prices
an interval). Take one commodity with demand `1` and three paths `A, M, C` with travel times
`τ_A = x_A`, `τ_M = x_M + 1` and `τ_C = x_C + 2`. Pollutant `0` is emitted at rates `(2, 1, 0)` and
pollutant `1` at rates `(0, 1, 0)`. The budget is `B = (2, 0)`. Then:
1. `τ` is strictly monotone.
2. The price vectors `(0, 0)` and `(3, 0)` strictly implement `B`: every Wardrop equilibrium respects
   `B`.
3. Their midpoint `(3/2, 0)` does not: the flow `(0, 1/4, 3/4)` is an equilibrium with `G₁ = 1/4 > 0`.
4. Hence the set `S` of strictly implementing price vectors is not convex. -/
theorem section_4_3_multi_pollutant_nonconvex_prices :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip + ![0, 1, 2] ip.2
    let g0 : Fin 2 → N.Path → ℝ := fun j ip => ![![2, 1, 0], ![0, 1, 0]] j ip.2
    let B : Fin 2 → ℝ := ![2, 0]
    let S : Set (Fin 2 → ℝ) := {l | (∀ j, 0 ≤ l j) ∧
      ∀ x ∈ N.WE τ (Inst.constExt g0) l, N.Respects (Inst.constExt g0) B x}
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    (0 : Fin 2 → ℝ) ∈ S ∧ ![3, 0] ∈ S ∧ ![3 / 2, 0] ∉ S ∧ ¬ Convex ℝ S := by sorry

end CarbonPricingTraffic
