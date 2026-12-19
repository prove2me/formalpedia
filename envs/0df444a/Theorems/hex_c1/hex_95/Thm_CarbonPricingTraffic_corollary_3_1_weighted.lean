-- Prove2me | Theorems.hex_c1.hex_95.Thm_CarbonPricingTraffic_corollary_3_1_weighted
-- name    : CarbonPricingTraffic.corollary_3_1_weighted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:23:32.835908+00:00
-- url     : https://prove2.me/theorems/c1952f2c-b031-5eeb-96b6-7ec589abbdc0
-- title:
--   Corollary 3.1 for weighted price vectors: explicit price driving equilibria to minimal weighted emissions
-- statement:
--   Corollary 3.1 of the source gives, for one pollutant with constant emission rates, an explicit price beyond which every Wardrop equilibrium attains the minimal feasible emissions. This theorem transfers that bound to several pollutants priced along a fixed direction $w$, the setting of Remark 4.1.
--
--   Let $F$ be the set of feasible flows and let the travel times $\tau$ be continuous on $F$. Let $J$ be a finite set of pollutants with constant, nonnegative emission rates $g_{j,p} \ge 0$, write $G_j(x) = \sum_p g_{j,p} x_p$, and let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria of $c^\lambda_p = \tau_p + \sum_j \lambda_j g_{j,p}$. Fix weights $w \in \mathbb{R}^J_{\ge 0}$ and define the weighted emission rates
--   $$
--   \tilde g_p = \sum_{j \in J} w_j\, g_{j,p} .
--   $$
--   Write $\mathrm{WE}_1(\tilde g, t)$ for the equilibria of the single-pollutant costs $\tau_p + t\,\tilde g_p$. Then:
--
--   1. For every $t \in \mathbb{R}$, $\mathrm{WE}(t\,w) = \mathrm{WE}_1(\tilde g, t)$.
--   2. For every flow $x$, $\sum_p \tilde g_p x_p = \sum_j w_j G_j(x)$.
--   3. For each commodity $i$, let $\bar\tau_i$ and $\underline\tau_i$ be the supremum and infimum of $\tau_{i,p}(x)$ over $x \in F$ and $p \in P_i$. Let $\tilde g^*_i$ and $\tilde g^\circ_i$ be the smallest and second-smallest values of $\tilde g$ on $P_i$. Let $T_i = (\bar\tau_i - \underline\tau_i)/(\tilde g^\circ_i - \tilde g^*_i)$, or $T_i = 0$ if all paths of $i$ have the same weighted rate. If $t \ge 0$ and $t > T_i$ for every $i$, then every $x \in \mathrm{WE}(t\,w)$ satisfies
--   $$
--   \sum_j w_j G_j(x) \le \sum_j w_j G_j(y) \qquad \text{for all } y \in F .
--   $$
--
--   A regulator who prices the pollutants in fixed proportions $w$ (for example, by their damage per unit) can therefore reach the minimum weighted damage with the explicit price level of Corollary 3.1, computed for the weighted rates $\tilde g$.
--
--   **Formalization Note.** The threshold $T_i$ is `Inst.cor31Term τ g̃ i` from the Corollary 3.1 formalization.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Corollary 3.1 (p. 13) and Remark 4.1 (p. 25, weighted externality and price vectors α·w).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_d6.hex_22.Def_CarbonPricingTraffic_Threshold

namespace CarbonPricingTraffic

/-- **Corollary 3.1 for a weighted price vector: scaled-up prices drive every equilibrium to a
minimizer of the weighted emissions** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2: Corollary 3.1, p. 13, for one pollutant, combined with the
weighted externality `G̃ = ⟨w, G⟩` and price vectors `α w` of Remark 4.1, p. 25). Let `τ` be continuous
on `F`, let the externalities be constant and nonnegative, `g_{j,p} ≥ 0`, let `w ≥ 0` be a weight
vector, and let `g̃_p = ∑_j w_j g_{j,p}`.
1. For every `t`, `WE(t w) = WE₁(g̃, t)`: the price vector `t w` acts as the single price `t` on `g̃`.
2. `G̃(x) := ∑_p g̃_p x_p = ∑_j w_j G_j(x)`.
3. If `t ≥ 0` exceeds every Corollary 3.1 threshold `(τ̄_i − τ_i)/(g̃°_i − g̃*_i)` of `g̃`, then
   every `x ∈ WE(t w)` minimizes the weighted emissions `∑_j w_j G_j` over `F`. -/
theorem corollary_3_1_weighted (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    let gw : N.Path → ℝ := fun ip => ∑ j, w j * g0 j ip
    (∀ t : ℝ, N.WE τ (Inst.constExt g0) (t • w) = N.WE1 τ gw t) ∧
    (∀ x : N.Flow, N.G1 gw x = ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x) ∧
    ∀ t : ℝ, 0 ≤ t → (∀ i, Inst.cor31Term τ gw i < t) →
      ∀ x ∈ N.WE τ (Inst.constExt g0) (t • w), ∀ y ∈ N.feasible,
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤
          ∑ j, w j * Inst.totalExt (Inst.constExt g0) j y := by sorry

end CarbonPricingTraffic
