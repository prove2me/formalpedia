-- Prove2me | Theorems.hex_6b.hex_da.Thm_CarbonPricingTraffic_remark_4_1_scaling_threshold
-- name    : CarbonPricingTraffic.remark_4_1_scaling_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:45:52.68862+00:00
-- url     : https://prove2.me/theorems/6bda71a8-3164-5925-8de7-621227f0f12b
-- title:
--   Pricing along a fixed direction with a convex potential: the implementing scalings form a ray
-- statement:
--   When the travel times have a convex potential, scaling a fixed price direction has a clean threshold structure. Below a critical factor $t_0$ no equilibrium meets the weighted budget, at $t_0$ some equilibrium meets it, and above $t_0$ every equilibrium meets it. This is the property that makes the binary search mentioned in Remark 4.1 of the source correct.
--
--   Let $F$ be the set of feasible flows, and let the travel times $\tau$ be continuous on $F$ with a convex potential $\Phi$ (Definition 4.1). Let $J$ be a finite set of pollutants with constant, nonnegative emission rates $g_{j,p} \ge 0$, write $G_j(x) = \sum_p g_{j,p} x_p$, and let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria of $c^\lambda_p = \tau_p + \sum_j \lambda_j g_{j,p}$. Fix weights $w \in \mathbb{R}^J_{\ge 0}$ and a bound $b$, and suppose that some $t \ge 0$ admits $x \in \mathrm{WE}(t w)$ with $\sum_j w_j G_j(x) \le b$. Then there is $t_0 \ge 0$ such that:
--
--   1. some $x \in \mathrm{WE}(t_0 w)$ satisfies $\sum_j w_j G_j(x) \le b$;
--   2. for every $0 \le t < t_0$ and every $x \in \mathrm{WE}(t w)$, $\sum_j w_j G_j(x) > b$;
--   3. for every $t > t_0$ and every $x \in \mathrm{WE}(t w)$, $\sum_j w_j G_j(x) \le b$.
--
--   Remark 4.1 of the source extends the monotonicity of Lemma 4.1 to price vectors $\alpha w$ and notes that this monotonicity allows a binary search for the minimal price. The theorem states the resulting dichotomy precisely: the weighted budget is strictly implemented by every scaling above $t_0$ and by none below it. Contrast [section_4_3_multi_pollutant_not_upward_closed](p2m:theorem/0f978f56-76bc-5134-90c0-63e7ba22b3dd), where raising a single coordinate of the price vector breaks a budget. Along a ray, and for a weighted budget, this cannot happen.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Remark 4.1 (p. 25, monotonicity along α·w and the binary search for the minimal price); Lemma 5.6 (p. 34).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Pricing along a fixed direction with a convex potential: the implementing scalings form a
ray** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2: Remark 4.1, p. 25, monotonicity of the weighted externality along price vectors
`α w`, and the binary search for the minimal price that it enables; Lemma 5.6, p. 34). Let `τ` be
continuous with a convex potential `Φ` on `F`, let the externalities be constant and nonnegative,
let `w ≥ 0`, and suppose some scaling `t ≥ 0` admits `x ∈ WE(t w)` with `∑_j w_j G_j(x) ≤ b`. Then
there is a threshold `t₀ ≥ 0` such that:
1. some `x ∈ WE(t₀ w)` has `∑_j w_j G_j(x) ≤ b`;
2. for `0 ≤ t < t₀`, every `x ∈ WE(t w)` has `∑_j w_j G_j(x) > b`;
3. for `t > t₀`, every `x ∈ WE(t w)` has `∑_j w_j G_j(x) ≤ b`. -/
theorem remark_4_1_scaling_threshold (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (b : ℝ)
    (hb : ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) (t • w),
      ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      (∃ x ∈ N.WE τ (Inst.constExt g0) (t₀ • w),
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b) ∧
      (∀ t : ℝ, 0 ≤ t → t < t₀ → ∀ x ∈ N.WE τ (Inst.constExt g0) (t • w),
        b < ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x) ∧
      ∀ t : ℝ, t₀ < t → ∀ x ∈ N.WE τ (Inst.constExt g0) (t • w),
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b := by sorry

end CarbonPricingTraffic
