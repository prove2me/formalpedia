-- Prove2me | Theorems.hex_cc.hex_06.Thm_CarbonPricingTraffic_section_1_2_min_revenue_system_optimum
-- name    : CarbonPricingTraffic.section_1_2_min_revenue_system_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:02:14.865351+00:00
-- url     : https://prove2.me/theorems/cc0659c3-1137-57a2-940e-d84bff1a20af
-- title:
--   Minimum-revenue tolls enforcing the system optimum exist
-- statement:
--   Marginal-cost tolls enforce the system optimum (Beckmann et al.), but they usually collect more than necessary. Among all tolls enforcing the system optimum, Dial minimizes the total revenue collected. This theorem shows that such a minimum-revenue toll vector exists and collects at most as much as the marginal-cost tolls.
--
--   Let $E$ be a finite set of edges and let each commodity–path pair $(i,p)$ use some of the edges. Each edge has a differentiable travel time $t_e$ with $t_e'(z)\ge0$ for $z\ge0$. Path costs are separable, $\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e)$, where $x_e$ is the edge load. Let $x^*$ be a **system optimum**, i.e. a feasible flow minimizing $\sum_{(i,p)}\tau_{i,p}(x)x_{i,p}$. Then there is a toll vector $\theta^*\in\mathbb R^E_{\ge0}$ such that:
--
--   1. $x^*$ is a Wardrop equilibrium of the tolled costs $\tau_{i,p}(x)+\sum_{e\in p}\theta^*_e$;
--   2. its revenue $\sum_ex^*_e\theta^*_e$ is minimal among all nonnegative toll vectors with property 1;
--   3. in particular,
--   $$\sum_ex^*_e\,\theta^*_e\le\sum_e(x^*_e)^2\,t_e'(x^*_e),$$
--   the revenue of the marginal-cost tolls $\theta_e=x^*_e\,t_e'(x^*_e)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Beckmann et al. [5]: marginal-cost tolls impose the system optimum; toll polyhedron; Dial [18, 19]: minimizing the total tolls collected)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Minimum-revenue tolls enforcing the system optimum** (Beckmann et al. and Dial, as cited in
Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 1.2, p. 8: marginal-cost tolls impose the system-optimal flow, the enforcing tolls form a
polyhedron, and Dial minimizes the total tolls collected over it). Let the edge travel times `t_e`
be differentiable with derivative `t'_e ≥ 0` on `ℝ_{≥0}`, let path costs be
`τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)` and let `x*` be a system optimum. Then there is a nonnegative edge
toll vector `θ*` under which `x*` is a Wardrop equilibrium, whose total revenue `∑_e θ*_e x*_e` is
minimal among all such toll vectors, and in particular is at most the revenue
`∑_e (x*_e)² t'_e(x*_e)` of the marginal-cost tolls. -/
theorem section_1_2_min_revenue_system_optimum (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (ht' : ∀ e z, 0 ≤ z → 0 ≤ t' e z) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    ∀ xs ∈ N.feasible, (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ y ip * y ip) →
      ∃ θs : E → ℝ, ((∀ e, 0 ≤ θs e) ∧
          N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θs e) xs) ∧
        (∀ θ : E → ℝ, (∀ e, 0 ≤ θ e) →
          N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) xs →
          ∑ e, load xs e * θs e ≤ ∑ e, load xs e * θ e) ∧
        ∑ e, load xs e * θs e ≤ ∑ e, load xs e * (load xs e * t' e (load xs e)) := by sorry

end CarbonPricingTraffic
