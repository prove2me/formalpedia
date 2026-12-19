-- Prove2me | Theorems.hex_b4.hex_c3.Thm_CarbonPricingTraffic_section_6_bpr_gap_load_distance
-- name    : CarbonPricingTraffic.section_6_bpr_gap_load_distance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:54:00.245471+00:00
-- url     : https://prove2.me/theorems/b4c3f5de-1718-51df-b7a2-49e0f8f30e33
-- title:
--   BPR networks: the Frank–Wolfe gap controls edge loads in fifth power
-- statement:
--   The computational study (Section 6, p. 35) uses the BPR travel times of equation (15),
--   $$\tau_e(x_e)=\alpha_e\Bigl(1+\beta_e\bigl(x_e/\gamma_e\bigr)^4\Bigr),$$
--   and approximates each equilibrium by a Frank–Wolfe method that stops once the relative gap is below $0.0001\%$. These travel times are not strongly increasing (their derivative vanishes at zero load), so a quadratic error bound in terms of the gap does not apply. This theorem gives the bound that does hold for them: a fifth-power bound.
--
--   **Setting.** Let $E$ be a finite set of edges, and write $e\in p$ if path $p$ of commodity $i$ uses edge $e$. The load of edge $e$ under a path flow $z$ is $z_e=\sum_{(i,p):\,e\in p}z_{i,p}$. Path costs are
--   $$c_{i,p}(z)=\sum_{e\in p}\Bigl(\alpha_e\bigl(1+\beta_e(z_e/\gamma_e)^4\bigr)+\theta_e\Bigr),$$
--   where $\theta_e$ is an arbitrary constant charge per edge, for instance $\theta_e=\lambda g_e$ for a carbon price $\lambda$ and emission factors $g_e$. Let $\kappa\ge0$ satisfy
--   $$\kappa\le\frac{\alpha_e\beta_e}{\gamma_e^4}\qquad\text{for every edge }e .$$
--   For a feasible flow $x$, the Frank–Wolfe gap is $\mathrm{gap}(x)=\sum_{(i,p)}c_{i,p}(x)x_{i,p}-\sum_i d_i\min_p c_{i,p}(x)$.
--
--   **Statement.** If $x^*$ is a Wardrop equilibrium for $c$ and $x$ is any feasible flow, then
--   $$\kappa\sum_{e\in E}\bigl|x_e-x^*_e\bigr|^5\le\mathrm{gap}(x),$$
--   and in particular $\kappa\,|x_e-x^*_e|^5\le\mathrm{gap}(x)$ for every edge $e$.
--
--   So when all edges are congestible ($\kappa>0$), every edge load of a Frank–Wolfe iterate lies within $(\mathrm{gap}(x)/\kappa)^{1/5}$ of the equilibrium load, for every carbon or cordon price that enters through constant edge charges. With a relative gap $\varepsilon$, this distance is at most $(\varepsilon\,\langle c(x),x\rangle/\kappa)^{1/5}$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35, eq. (15) (BPR travel times) and the Frank-Wolfe relative-gap stopping rule; proof via Lemma 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Frank–Wolfe gap and edge loads for BPR travel times** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35: BPR travel times
`τ_e(x_e) = α_e (1 + β_e (x_e/γ_e)^4)` (eq. (15)), equilibria approximated by Frank–Wolfe
"terminating … when the relative gap falls below 0.0001%"). Let `E` be a finite set of edges,
`uses (i,p) e` say that path `p` of commodity `i` uses `e`, and let path costs be
`c_{i,p}(z) = ∑_{e ∈ p} (α_e (1 + β_e (z_e/γ_e)^4) + θ_e)` with edge loads `z_e`, where `θ_e` is any
constant per-edge charge (e.g. `λ g_e` for a carbon price). Let `κ ≥ 0` with
`κ ≤ α_e β_e / γ_e^4` for every edge. If `x*` is a Wardrop equilibrium and `x` is feasible with
Frank–Wolfe gap `gap(x) = ⟨c(x), x⟩ − ∑_i d_i min_p c_{i,p}(x)`, then
`κ ∑_e |x_e − x*_e|^5 ≤ gap(x)`; in particular `κ |x_e − x*_e|^5 ≤ gap(x)` for every edge. -/
theorem section_6_bpr_gap_load_distance (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α β γ θ : E → ℝ) (κ : ℝ)
    (hκ : 0 ≤ κ) (hκe : ∀ e, κ ≤ α e * β e / γ e ^ 4) (x xs : N.Flow) (hx : x ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    let c : N.Flow → N.Flow := fun z ip => ∑ e ∈ Finset.univ.filter (uses ip),
      (α e * (1 + β e * (load z e / γ e) ^ 4) + θ e)
    N.IsWardrop c xs →
    let gap : ℝ := ∑ ip, c x ip * x ip -
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    κ * ∑ e, |load x e - load xs e| ^ 5 ≤ gap ∧ ∀ e, κ * |load x e - load xs e| ^ 5 ≤ gap := by sorry

end CarbonPricingTraffic
