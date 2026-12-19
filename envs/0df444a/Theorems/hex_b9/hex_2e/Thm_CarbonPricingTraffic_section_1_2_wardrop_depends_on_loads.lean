-- Prove2me | Theorems.hex_b9.hex_2e.Thm_CarbonPricingTraffic_section_1_2_wardrop_depends_on_loads
-- name    : CarbonPricingTraffic.section_1_2_wardrop_depends_on_loads
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:47:12.248191+00:00
-- url     : https://prove2.me/theorems/b92e16eb-70de-5ed1-9240-da9f6a74fd8a
-- title:
--   Wardrop equilibria of edge-additive costs, and their enforcing tolls, depend only on edge loads
-- statement:
--   Section 1.2 of the source recalls that the road-toll vectors inducing the system-optimal flow form a polyhedron (Bergendorff et al., Hearn and Ramana, Larsson and Patriksson). In that literature the toll set is described through the system-optimal *edge* loads, not through a path flow. This theorem justifies doing so: for edge-additive costs, whether a flow is a Wardrop equilibrium depends only on its edge loads.
--
--   **Setting.** Let $E$ be a finite set of edges, and write $e\in p$ if path $p$ of commodity $i$ uses edge $e$. The load of edge $e$ under a path flow $z$ is
--   $$z_e=\sum_{(i,p):\,e\in p}z_{i,p}.$$
--   Path costs are edge-additive: for arbitrary functions $h_e:\mathbb R\to\mathbb R$,
--   $$c_{i,p}(z)=\sum_{e\in p}h_e(z_e).$$
--
--   **Statement.** Let $x$ and $y$ be feasible flows with the same edge loads, $x_e=y_e$ for all $e\in E$.
--
--   1. $x$ is a Wardrop equilibrium for $c$ if and only if $y$ is.
--   2. In particular, for edge travel times $t_e$, a toll vector $\theta\in\mathbb R^E$ makes $x$ a Wardrop equilibrium of the tolled costs $\sum_{e\in p}\bigl(t_e(z_e)+\theta_e\bigr)$ if and only if it does so for $y$. Thus the set of enforcing tolls of a flow depends only on its edge loads.
--
--   The two flows may use completely different sets of paths. A toll vector that enforces one path decomposition of the system-optimal loads therefore enforces every decomposition. Hence "the toll polyhedron of the system optimum" is well defined even when the system-optimal path flow is not unique.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2 (Related work), p. 8: toll polyhedron of the system-optimal flow (Bergendorff et al. [6], Hearn-Ramana [28], Larsson-Patriksson [37]); proof via Lemma 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Wardrop equilibria of edge-additive costs are determined by edge loads** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8:
Bergendorff et al., Hearn and Ramana, and Larsson and Patriksson describe "the set of road toll
vectors that induce the system-optimal flow" as a polyhedron defined through the system-optimal
edge loads; proof via Lemma 3.1, p. 10). Let `E` be a finite set of edges, `uses (i,p) e` say that
path `p` of commodity `i` uses `e`, and let path costs be edge-additive,
`c_{i,p}(x) = ∑_{e ∈ p} h_e(x_e)` with arbitrary edge cost functions `h_e` and edge loads
`x_e = ∑_{(i,p) : e ∈ p} x_{i,p}`.
1. If two feasible flows `x, y` have the same edge loads, then `x` is a Wardrop equilibrium if and
   only if `y` is.
2. Consequently, for edge travel times `t_e`, a toll vector `θ` enforces `x` (makes it a Wardrop
   equilibrium of `∑_{e ∈ p} (t_e(x_e) + θ_e)`) if and only if it enforces `y`: the set of
   enforcing tolls depends only on the edge loads. -/
theorem section_1_2_wardrop_depends_on_loads (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (x y : N.Flow)
    (hx : x ∈ N.feasible) (hy : y ∈ N.feasible)
    (hxy : ∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip =
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), y ip) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    (∀ h : E → ℝ → ℝ,
      N.IsWardrop (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) x ↔
        N.IsWardrop (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) y) ∧
    ∀ t : E → ℝ → ℝ,
      {θ : E → ℝ | N.IsWardrop
          (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), (t e (load z e) + θ e)) x} =
        {θ : E → ℝ | N.IsWardrop
          (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), (t e (load z e) + θ e)) y} := by sorry

end CarbonPricingTraffic
