-- Prove2me | Theorems.hex_6b.hex_32.Thm_CarbonPricingTraffic_section_1_2_system_optimum_iff_marginal_equilibrium
-- name    : CarbonPricingTraffic.section_1_2_system_optimum_iff_marginal_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:29:53.243279+00:00
-- url     : https://prove2.me/theorems/6b32d15b-6591-5d14-976b-5f457f41eb40
-- title:
--   System optima = Wardrop equilibria for marginal social costs (convex edge costs)
-- statement:
--   Beckmann, McGuire and Winsten observed that charging the difference between marginal social cost and marginal private cost turns the system optimum into an equilibrium (Section 1.2). Under convexity, this is an exact characterization: system optima are **precisely** the Wardrop equilibria for the marginal social costs.
--
--   Let $E$ be a finite set of edges and let each commodity–path pair $(i,p)$ use some of the edges. Each edge has a differentiable travel time $t_e$ with derivative $t_e'$, and the edge cost $z\mapsto z\,t_e(z)$ is **convex** on $[0,\infty)$; this holds e.g. for nondecreasing convex $t_e$. Path travel times and marginal social path costs are
--   $$\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e),\qquad mc_{i,p}(x)=\sum_{e\in p}\bigl(t_e(x_e)+x_e\,t_e'(x_e)\bigr),$$
--   where $x_e$ is the load of $x$ on edge $e$. Then for every feasible flow $x$:
--   $$x\ \text{minimizes}\ \sum_{(i,p)}\tau_{i,p}(y)\,y_{i,p}\ \text{over}\ y\in F\iff x\ \text{is a Wardrop equilibrium for}\ mc .$$
--
--   The forward direction is the marginal-cost toll theorem and needs no convexity. The converse uses convexity. It shows that computing a system optimum is itself an equilibrium problem, and that marginal-cost tolls $x_e t_e'(x_e)$ evaluated along the equilibrium implement exactly the system optima.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Beckmann et al. [5]: charging the difference between marginal social costs and marginal costs imposes the system-optimal flow); Beckmann, McGuire, Winsten, Studies in the Economics of Transportation (1956)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **System optima are exactly the equilibria for marginal social costs** (Beckmann, McGuire and
Winsten, as cited in Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1.2, p. 8: "charging the difference between marginal social costs and
marginal costs imposes the system-optimal flow in the equilibrium"). Let the edge travel times
`t_e` be differentiable with derivative `t'_e` and let the edge cost functions `z ↦ z · t_e(z)` be
convex on `ℝ_{≥0}`. With separable path costs `τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)` and marginal social
path costs `mc_{i,p}(x) = ∑_{e ∈ p} (t_e(x_e) + x_e t'_e(x_e))`, a feasible flow minimizes the total
travel time `∑ τ_{i,p}(x) x_{i,p}` over all feasible flows if and only if it is a Wardrop
equilibrium for `mc`. -/
theorem section_1_2_system_optimum_iff_marginal_equilibrium (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z)
    (hconv : ∀ e, ConvexOn ℝ (Set.Ici 0) fun z => z * t e z) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let mc : N.Flow → N.Flow := fun x ip =>
      ∑ e ∈ Finset.univ.filter (uses ip), (t e (load x e) + load x e * t' e (load x e))
    ∀ x ∈ N.feasible,
      ((∀ y ∈ N.feasible, ∑ ip, τ x ip * x ip ≤ ∑ ip, τ y ip * y ip) ↔ N.IsWardrop mc x) := by sorry

end CarbonPricingTraffic
