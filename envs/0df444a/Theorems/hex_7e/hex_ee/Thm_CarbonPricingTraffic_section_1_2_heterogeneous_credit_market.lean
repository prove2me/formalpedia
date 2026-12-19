-- Prove2me | Theorems.hex_7e.hex_ee.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_credit_market
-- name    : CarbonPricingTraffic.section_1_2_heterogeneous_credit_market
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:07:34.550265+00:00
-- url     : https://prove2.me/theorems/7eee6f1c-de12-5c41-a08b-056740feb28e
-- title:
--   Credit-market equilibria exist with heterogeneous values of time
-- statement:
--   This theorem shows that tradable credit markets have an equilibrium even when travellers differ in their value of time. Yang and Wang introduced the credit scheme for homogeneous players. Section 1.2 of the paper cites Wang et al. and Zhu et al. for the extension to heterogeneous values of time, and Section 1 notes that the model handles heterogeneous time–money trade-offs.
--
--   The governing agency issues $B_j$ credits of each class $j\in J$ and charges $g_{i,p,j}\ge0$ credits for travelling on path $p$ as commodity $i$. Credits are traded at a market price $\lambda_j\ge0$ (money per credit). Players of commodity $i$ have value of time $v_i>0$ (money per time unit), so in time units their generalized cost is
--   $$
--   c_{i,p}(x)=\tau_{i,p}(x)+\sum_{j\in J}\frac{\lambda_j}{v_i}\,g_{i,p,j} .
--   $$
--   Credit consumption is counted physically, independently of $v$: $G_j(x)=\sum_{i,p}g_{i,p,j}\,x_{i,p}$.
--
--   **Theorem.** Assume that $\tau$ is continuous on the set $F$ of feasible flows, that the credit charges are constant, and that some feasible flow uses at most $B_j$ credits of every class $j$. Then there are prices $\lambda\in\mathbb R^J_{\ge0}$ and a flow $x$ such that:
--
--   1. $x$ is a Wardrop equilibrium for the costs $c$;
--   2. $G_j(x)\le B_j$ for every $j$ (the market clears);
--   3. $\lambda_j\,(G_j(x)-B_j)=0$ for every $j$ (a credit class has a positive price only if all its credits are used).
--
--   So heterogeneity of time–money trade-offs does not threaten the existence of a market equilibrium, as long as credits are physical units. The result reduces to [market equilibria for every feasible budget](p2m:theorem/b20a1a0a-3953-5cd4-af0a-a0dffdaaffff) by rescaling each commodity's costs by its value of time.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 (carbon pricing with heterogeneous trade-offs; tradable credit schemes) and Section 1.2, p. 8 (Wang et al. [59], Zhu et al. [63]); market equilibria as in Section 5.3, pp. 33-34

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Tradable credit markets with heterogeneous values of time** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4, "Tradable
credit schemes" and "Carbon pricing" (heterogeneous trade-offs), and Section 1.2, p. 8, the
extension of Yang and Wang's credit scheme to heterogeneous players by Wang et al. and Zhu et al.).
Commodity `i` has value of time `v_i > 0`, so a player of commodity `i` on path `p` evaluates the
credit price `λ_j` as `λ_j / v_i` time units per credit and has generalized cost
`τ_{i,p}(x) + ∑_j (λ_j / v_i) g_{i,p,j}`, while credits are counted physically:
`G_j(x) = ∑ g_{i,p,j} x_{i,p}`. If `τ` is continuous on `F`, the credit charges are constant and the
issued credits `B` suffice for some feasible flow, then a market equilibrium exists: prices
`λ ≥ 0` and an equilibrium `x` for these costs with `G_j(x) ≤ B_j` and `λ_j (G_j(x) - B_j) = 0`. -/
theorem section_1_2_heterogeneous_credit_market (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (v : N.I → ℝ) (hv : ∀ i, 0 < v i)
    (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ ∃ x : N.Flow,
      N.IsWardrop (fun x ip => τ x ip + ∑ j, price j / v ip.1 * g0 j ip) x ∧
      N.Respects (Inst.constExt g0) B x ∧
      ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0 := by sorry

end CarbonPricingTraffic
