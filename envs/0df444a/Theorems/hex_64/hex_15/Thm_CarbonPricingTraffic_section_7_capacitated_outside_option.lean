-- Prove2me | Theorems.hex_64.hex_15.Thm_CarbonPricingTraffic_section_7_capacitated_outside_option
-- name    : CarbonPricingTraffic.section_7_capacitated_outside_option
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:05:56.155525+00:00
-- url     : https://prove2.me/theorems/6415f512-775f-5764-b0c6-324746295f04
-- title:
--   Capacitated public transport: side-constrained equilibria are equilibria with capacity surcharges
-- statement:
--   Section 7 (pp. 39–40) models elastic road demand through an outside option such as public transport, and leaves open the case in which public-transport *capacities* depend on participation. With a hard capacity, the usual Wardrop condition is replaced by a side-constrained equilibrium (Larsson and Patriksson, cited in Section 1.2, p. 8). This theorem shows that such equilibria are exactly the Wardrop equilibria in which each full outside option carries a nonnegative surcharge. The surcharge can be read as a waiting time or rationing cost.
--
--   **Setting.** Each commodity $i$ uses either a road path $p\in\mathcal P_i$ or its outside option $\varnothing$. The outside option has cost $o_i(q_i)$, an arbitrary function of the participation $q_i=x_{i,\varnothing}$, and capacity $C_i$. Road paths have arbitrary travel times $\tau_{i,p}$ of the road flow. Write $c(x)$ for the resulting cost vector of the extended game and $F'$ for its feasible flows, which split each demand $d_i$ between road paths and the outside option.
--
--   **Statement.** For a flow $x$ of the extended game, the following are equivalent.
--
--   1. **Wardrop equilibrium with capacity surcharges.** There are $\nu_i\ge0$ such that the following hold:
--       - $x$ is a Wardrop equilibrium when the cost of the outside option of each commodity $i$ is raised to $o_i(q_i)+\nu_i$;
--       - every capacity is respected, $q_i\le C_i$;
--       - surcharges are charged only on full options,
--   $$\nu_i\,(q_i-C_i)=0\qquad\text{for all }i.$$
--   2. **Side-constrained equilibrium.** $x\in F'$, $q_i\le C_i$ for all $i$, and
--   $$\langle c(x),x\rangle\le\langle c(x),y\rangle\qquad\text{for every }y\in F'\text{ with }y_{i,\varnothing}\le C_i\text{ for all }i .$$
--
--   Capacity limits on public transport therefore fit the pricing framework of the paper. They act like additional, endogenously priced "externality budgets" on the outside options, and the surcharges are their market-clearing prices.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, pp. 39-40 (outside option / public transport; capacities depending on participation left open); Section 1.2, p. 8 (side-constrained traffic equilibrium, Larsson-Patriksson [37]); Section 5.3 market equilibria

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Capacitated outside option: side-constrained equilibria and capacity surcharges**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, pp. 39–40: elastic demand via an outside option such as public
transport, with "capacities … depend[ing] on participation" left for future research; Section 1.2,
p. 8: side-constrained traffic equilibria of Larsson and Patriksson; proof via the market-equilibrium
characterization of Section 5.3). Each commodity `i` uses a road path or the outside option `none`
with cost `o_i(q_i)` (any function of its participation `q_i`), the road travel times `τ` are
arbitrary, and the outside option of commodity `i` has capacity `C_i`. For a flow `x` of the
extended game, the following are equivalent:
1. there are surcharges `ν_i ≥ 0` on the outside options such that `x` is a Wardrop equilibrium for
   the extended costs with `ν_i` added to the outside option of commodity `i`, every capacity is
   respected (`q_i ≤ C_i`), and `ν_i (q_i − C_i) = 0` (surcharges only on full options);
2. `x` is a side-constrained equilibrium: `x` is feasible, respects the capacities, and
   `⟨c(x), x⟩ ≤ ⟨c(x), y⟩` for every feasible `y` respecting the capacities. -/
theorem section_7_capacitated_outside_option (N : Inst) (τ : N.Flow → N.Flow)
    (o : N.I → ℝ → ℝ) (C : N.I → ℝ) :
    let N' : Inst := { I := N.I, P := fun i => Option (N.P i), d := N.d, d_pos := N.d_pos }
    let road : N'.Flow → N.Flow := fun x ip => x ⟨ip.1, some ip.2⟩
    let τ' : N'.Flow → N'.Flow := fun x ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) (o ip.1 (x ⟨ip.1, none⟩))
        (fun p => τ (road x) ⟨ip.1, p⟩)
    ∀ x : N'.Flow,
      (∃ ν : N.I → ℝ, (∀ i, 0 ≤ ν i) ∧
        N'.IsWardrop (fun y ip => τ' y ip +
          Option.elim (ip.2 : Option (N.P ip.1)) (ν ip.1) (fun _ => 0)) x ∧
        (∀ i, x ⟨i, none⟩ ≤ C i) ∧ ∀ i, ν i * (x ⟨i, none⟩ - C i) = 0) ↔
      (x ∈ N'.feasible ∧ (∀ i, x ⟨i, none⟩ ≤ C i) ∧
        ∀ y ∈ N'.feasible, (∀ i, y ⟨i, none⟩ ≤ C i) →
          ∑ ip, τ' x ip * x ip ≤ ∑ ip, τ' x ip * y ip) := by sorry

end CarbonPricingTraffic
