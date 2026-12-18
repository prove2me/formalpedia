-- Prove2me | Theorems.hex_a9.hex_98.Thm_CarbonPricingTraffic_section_1_2_toll_polyhedron
-- name    : CarbonPricingTraffic.section_1_2_toll_polyhedron
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:10:08.379572+00:00
-- url     : https://prove2.me/theorems/a998d394-ca61-5710-9001-b9034047c410
-- title:
--   The tolls enforcing the system optimum form a nonempty polyhedron
-- statement:
--   Let $E$ be a finite set of edges, and say that path $p$ of commodity $i$ uses edge $e$ when $e\in p$. A vector of edge tolls $\theta\in\mathbb R^E$ **enforces** a feasible flow $u$ if $\theta\ge0$ and $u$ is a Wardrop equilibrium for the tolled costs
--   $$\tau_{i,p}(x)+\sum_{e\in p}\theta_e .$$
--   Write $T(u)$ for the set of tolls that enforce $u$.
--
--   1. For every cost function $\tau$ and every feasible flow $u$, the set $T(u)$ is a polyhedron: there are finitely many vectors $a_k\in\mathbb R^E$ and numbers $b_k$ such that
--   $$T(u)=\{\theta\in\mathbb R^E:\ \langle a_k,\theta\rangle\le b_k\ \text{for all }k\}.$$
--   2. Let the edges have separable travel times $t_e$ that are differentiable and nondecreasing on $\mathbb R_{\ge0}$, let $\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e)$, and let $x^*$ be a system optimum, a feasible flow minimizing the total travel time $\sum_{(i,p)}\tau_{i,p}(x)x_{i,p}$. Then $T(x^*)$ is nonempty: it contains the marginal-cost tolls $\theta_e=x^*_e\,t'_e(x^*_e)$.
--
--   This is the result of Bergendorff, Hearn and Larsson, of Hearn and Ramana, and of Larsson and Patriksson, cited in the related-work section: the toll vectors inducing the system-optimal flow form a nonempty polyhedron. Optimizing an affine function over this polyhedron, as in Dial's algorithms, is therefore a linear program.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2 (Related work), p. 8 ('Bergendorff et al. [6], Hearn and Ramana [28], and Larsson and Patriksson [37] showed that the set of road toll vectors that induce the system-optimal flow is a polyhedron'), and Section 1, p. 4 ('Road pricing')

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The enforcing tolls form a polyhedron** (Bergendorff, Hearn and Larsson; Hearn and Ramana;
Larsson and Patriksson, as cited in Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8: "the set of road toll vectors that induce
the system-optimal flow is a polyhedron", in the road-pricing special case of the model, Section 1,
p. 4). Let `E` be a finite set of edges and `uses (i,p) e` say that path `p` of commodity `i` uses
`e`.
1. For every cost function `τ` and every feasible flow `u`, the set of nonnegative edge tolls `θ`
   for which `u` is a Wardrop equilibrium of the tolled costs `τ_{i,p}(x) + ∑_{e ∈ p} θ_e` is a
   polyhedron: the solution set of finitely many linear inequalities `⟨a_k, θ⟩ ≤ b_k`.
2. For differentiable separable edge travel times `t_e` that are nondecreasing on `ℝ_{≥0}`
   (`t'_e ≥ 0` there), path costs `τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)` and a system optimum `x*`
   (minimizing `∑ τ_{i,p}(x) x_{i,p}` over `F`), this polyhedron is nonempty for `u = x*`: it
   contains the marginal-cost tolls `θ_e = x*_e t'_e(x*_e)`. -/
theorem section_1_2_toll_polyhedron (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] :
    (∀ (τ : N.Flow → N.Flow) (u : N.Flow), u ∈ N.feasible →
      ∃ (K : Type) (_ : Fintype K) (a : K → E → ℝ) (b : K → ℝ),
        {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
            N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u} =
          {θ | ∀ k, ∑ e, a k e * θ e ≤ b k}) ∧
    ∀ (t t' : E → ℝ → ℝ), (∀ e z, HasDerivAt (t e) (t' e z) z) → (∀ e z, 0 ≤ z → 0 ≤ t' e z) →
      ∀ xs ∈ N.feasible,
        let load : N.Flow → E → ℝ := fun x e =>
          ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
        let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
        (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ y ip * y ip) →
          (fun e => load xs e * t' e (load xs e)) ∈
            {θ : E → ℝ | (∀ e, 0 ≤ θ e) ∧
              N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) xs} := by sorry

end CarbonPricingTraffic
