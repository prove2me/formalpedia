-- Prove2me | Theorems.hex_ac.hex_36.Thm_CarbonPricingTraffic_section_1_2_min_revenue_tolls
-- name    : CarbonPricingTraffic.section_1_2_min_revenue_tolls
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:42:07.505382+00:00
-- url     : https://prove2.me/theorems/ac369bf3-47c2-5c6d-a912-bf3ae6deb7eb
-- title:
--   Minimum-revenue enforcing tolls exist (optimizing over the toll polyhedron)
-- statement:
--   Section 1.2 recalls that the toll vectors enforcing a given flow form a polyhedron, and that Dial optimized affine functions over it, for instance to minimize the total toll revenue collected from users. This theorem shows that such minimizers exist.
--
--   Let $E$ be a finite set of edges. Each commodity–path pair $(i,p)$ uses some of the edges. Let $\tau$ be an arbitrary path cost function and $u\in F$ a feasible flow. Call a toll vector $\theta\in\mathbb R^E$ **enforcing** if $\theta\ge0$ and $u$ is a Wardrop equilibrium of the tolled costs
--   $$\tau_{i,p}(x)+\sum_{e\in p}\theta_e .$$
--   Assume that at least one enforcing toll vector exists. For example, by the marginal-cost toll theorem this holds when $u$ is a system optimum of separable nondecreasing differentiable travel times.
--
--   Then for every **nonnegative** weight vector $w\in\mathbb R^E_{\ge0}$ there is an enforcing toll vector $\theta^*$ with
--   $$\sum_{e}w_e\theta^*_e\le\sum_ew_e\theta_e\qquad\text{for every enforcing toll vector }\theta .$$
--
--   Taking $w_e=u_e$, the load of $u$ on edge $e$, the objective $\sum_eu_e\theta_e$ is the total toll revenue. So among all tolls inducing $u$, there is one collecting the least revenue.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (the toll polyhedron of Bergendorff et al., Hearn and Ramana, Larsson and Patriksson; Dial [18, 19]: minimization of the total tolls collected over that polyhedron)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Optimizing over the enforcing toll polyhedron: minimum-revenue tolls exist** (Dial, as cited in
Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 1.2, p. 8: "Dial [18, 19] devised algorithms that optimize an affine function over that
polyhedron, such as the minimization of the total tolls collected from the traffic users"). Let
`E` be a finite set of edges, `uses (i,p) e` say that path `p` of commodity `i` uses `e`, `τ` any
path cost function and `u` a feasible flow, and suppose some nonnegative edge toll vector makes `u`
a Wardrop equilibrium of the tolled costs `τ_{i,p}(x) + ∑_{e ∈ p} θ_e`. Then for every nonnegative
weight vector `w` (for instance `w_e = u_e`, the load of `u` on `e`, for which `∑_e w_e θ_e` is the
total toll revenue) some enforcing toll vector minimizes `∑_e w_e θ_e` over all enforcing toll
vectors. -/
theorem section_1_2_min_revenue_tolls (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (τ : N.Flow → N.Flow)
    (u : N.Flow) (hu : u ∈ N.feasible) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hne : {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
      N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u}.Nonempty) :
    ∃ θs ∈ {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
        N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u},
      ∀ θ ∈ {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
        N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u},
        ∑ e, w e * θs e ≤ ∑ e, w e * θ e := by sorry

end CarbonPricingTraffic
