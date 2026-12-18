-- Prove2me | Theorems.hex_ce.hex_89.Thm_CarbonPricingTraffic_section_1_2_marginal_cost_tolls
-- name    : CarbonPricingTraffic.section_1_2_marginal_cost_tolls
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:07:00.237485+00:00
-- url     : https://prove2.me/theorems/ce89b262-44e2-5956-9c4c-af256528c037
-- title:
--   Marginal-cost tolls enforce the system optimum
-- statement:
--   Let $E$ be a finite set of edges, and say that path $p$ of commodity $i$ uses edge $e$ when $e\in p$. Every edge has a separable travel time $t_e:\mathbb R\to\mathbb R$ that is differentiable with derivative $t'_e$. For a path flow $x$, the edge loads are $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$ and the path travel times are
--   $$\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e).$$
--   Let $x^*$ be a **system optimum**, that is, a feasible flow minimizing the total travel time
--   $$C(x)=\sum_{(i,p)}\tau_{i,p}(x)\,x_{i,p}=\sum_{e\in E}x_e\,t_e(x_e)$$
--   over the set $F$ of feasible flows. Define the **marginal-cost tolls**
--   $$\theta_e=x^*_e\,t'_e(x^*_e),\qquad e\in E.$$
--   Then:
--
--   1. $x^*$ is a Wardrop equilibrium for the tolled costs $\tau_{i,p}(x)+\sum_{e\in p}\theta_e$;
--   2. if every $t'_e$ is nonnegative on $\mathbb R_{\ge0}$, so that the travel times are nondecreasing, then $\theta_e\ge0$ for every edge.
--
--   This is the classical result of Beckmann, McGuire and Winsten cited in the related-work section: charging the difference between marginal social cost and marginal private cost imposes the system-optimal flow in equilibrium. It is the road-pricing special case of the model, with one externality class per edge and $g_{i,p,e}=1$ if $e\in p$. No convexity is needed: the statement uses only the first-order optimality of $x^*$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2 (Related work), p. 8 ('Beckmann et al. [5] showed that charging the difference between marginal social costs and marginal costs imposes the system-optimal flow in the equilibrium'), and Section 1, p. 4 ('Road pricing'); original: Beckmann, McGuire, Winsten, Studies in the Economics of Transportation, 1956

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Marginal-cost tolls enforce the system optimum** (Beckmann, McGuire and Winsten, as cited in
Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1.2, p. 8: "charging the difference between marginal social costs and
marginal costs imposes the system-optimal flow in the equilibrium", in the road-pricing special case
of the model, Section 1, p. 4, with `J = E` and `g_{i,p,e} = 1` if `e ∈ p`). Let `E` be a finite set
of edges, `uses (i,p) e` say that path `p` of commodity `i` uses `e`, and let every edge have a
differentiable separable travel time `t_e` with derivative `t'_e`. Path travel times are
`τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)` with edge loads `x_e = ∑_{(i,p) uses e} x_{i,p}`. If `x*` is a
system optimum (it minimizes the total travel time `∑_{(i,p)} τ_{i,p}(x) x_{i,p}` over `F`), then
with the marginal-cost tolls `θ_e = x*_e · t'_e(x*_e)` the flow `x*` is a Wardrop equilibrium for the
tolled costs `τ_{i,p}(x) + ∑_{e ∈ p} θ_e`; the tolls are nonnegative when every `t_e` is
nondecreasing on `ℝ_{≥0}` (`t'_e ≥ 0` there). -/
theorem section_1_2_marginal_cost_tolls (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (xs : N.Flow) (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ y ip * y ip) →
      N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) xs ∧
      ((∀ e z, 0 ≤ z → 0 ≤ t' e z) → ∀ e, 0 ≤ θ e) := by sorry

end CarbonPricingTraffic
