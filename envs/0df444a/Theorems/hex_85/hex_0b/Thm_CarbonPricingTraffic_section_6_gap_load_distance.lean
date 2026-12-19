-- Prove2me | Theorems.hex_85.hex_0b.Thm_CarbonPricingTraffic_section_6_gap_load_distance
-- name    : CarbonPricingTraffic.section_6_gap_load_distance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:49:46.880566+00:00
-- url     : https://prove2.me/theorems/850b1476-311f-5464-8ba2-208a28684a79
-- title:
--   A small Frank–Wolfe gap forces edge loads and emissions close to equilibrium
-- statement:
--   In the computational study (Section 6, p. 35), the equilibrium at each sampled price is approximated by a Frank–Wolfe method. The method stops once the relative gap is below $0.0001\%$, and the emission and travel-time curves are then evaluated at these approximate flows. This theorem quantifies how far such an approximate flow can be from a true equilibrium, measured in edge loads and in any edge-weighted total such as emissions.
--
--   **Setting.** Let $E$ be a finite set of edges, and write $e\in p$ if path $p$ of commodity $i$ uses edge $e$. The load of edge $e$ under a path flow $z$ is $z_e=\sum_{(i,p):\,e\in p}z_{i,p}$. Path costs are edge-additive,
--   $$c_{i,p}(z)=\sum_{e\in p}h_e(z_e),$$
--   for example $h_e(z)=t_e(z)+\lambda g_e$, a travel time plus a carbon price. Every edge cost is assumed to be $\mu$-strongly increasing for some $\mu>0$:
--   $$\mu\,(a-b)^2\le\bigl(h_e(a)-h_e(b)\bigr)(a-b)\qquad\text{for all }a,b\in\mathbb R .$$
--   For a feasible flow $x$, the Frank–Wolfe gap is
--   $$\mathrm{gap}(x)=\sum_{(i,p)}c_{i,p}(x)\,x_{i,p}-\sum_{i}d_i\min_{p\in\mathcal P_i}c_{i,p}(x).$$
--   Dividing it by $\langle c(x),x\rangle$ gives the relative gap used as the stopping rule.
--
--   **Statement.** Let $x^*$ be a Wardrop equilibrium for $c$ and let $x$ be any feasible flow. Then:
--
--   1. the edge loads satisfy
--   $$\mu\sum_{e\in E}\bigl(x_e-x^*_e\bigr)^2\le\mathrm{gap}(x);$$
--   2. for every weight vector $w\in\mathbb R^E$, for instance per-unit emissions $w_e=g_e$,
--   $$\mu\Bigl(\sum_{e}w_e x_e-\sum_e w_e x^*_e\Bigr)^2\le\Bigl(\sum_e w_e^2\Bigr)\,\mathrm{gap}(x).$$
--
--   In particular, if the relative gap is at most $\varepsilon$, then the total emission of $x$ differs from the equilibrium emission by at most $\|w\|_2\sqrt{\varepsilon\,\langle c(x),x\rangle/\mu}$. The emission values plotted from approximate equilibria are therefore within a computable distance of the exact ones whenever the edge costs are strongly increasing.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35 (Frank-Wolfe terminated at relative gap 0.0001%; emission curves of Section 6.2 evaluated at the approximate flows); proof via Lemma 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **What a small Frank–Wolfe gap guarantees about edge loads and emissions** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35:
equilibria at each sampled price are approximated by "a simple Frank–Wolfe type algorithm …
terminating Frank–Wolfe when the relative gap falls below 0.0001%", and the emission curves of
Section 6.2 are evaluated at these approximate flows). Let `E` be a finite set of edges,
`uses (i,p) e` say that path `p` of commodity `i` uses `e`, and let path costs be edge-additive,
`c_{i,p}(z) = ∑_{e ∈ p} h_e(z_e)` with edge loads `z_e`, where every edge cost (e.g. travel time
plus a carbon price, `h_e(z) = t_e(z) + λ g_e`) is `μ`-strongly increasing:
`μ (a − b)² ≤ (h_e(a) − h_e(b)) (a − b)` with `μ > 0`. Let `x*` be a Wardrop equilibrium and `x` any
feasible flow with Frank–Wolfe gap `gap(x) = ⟨c(x), x⟩ − ∑_i d_i min_p c_{i,p}(x)`. Then
1. `μ ∑_e (x_e − x*_e)² ≤ gap(x)`;
2. for all edge weights `w` (e.g. per-unit emissions), the weighted totals satisfy
   `μ (∑_e w_e x_e − ∑_e w_e x*_e)² ≤ (∑_e w_e²) · gap(x)`. -/
theorem section_6_gap_load_distance (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (h : E → ℝ → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hmon : ∀ e a b, μ * (a - b) ^ 2 ≤ (h e a - h e b) * (a - b))
    (x xs : N.Flow) (hx : x ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    let c : N.Flow → N.Flow := fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)
    N.IsWardrop c xs →
    let gap : ℝ := ∑ ip, c x ip * x ip -
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    μ * ∑ e, (load x e - load xs e) ^ 2 ≤ gap ∧
    ∀ w : E → ℝ, μ * (∑ e, w e * load x e - ∑ e, w e * load xs e) ^ 2 ≤ (∑ e, w e ^ 2) * gap := by sorry

end CarbonPricingTraffic
