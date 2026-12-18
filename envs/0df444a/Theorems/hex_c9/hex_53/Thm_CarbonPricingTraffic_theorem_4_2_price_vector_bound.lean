-- Prove2me | Theorems.hex_c9.hex_53.Thm_CarbonPricingTraffic_theorem_4_2_price_vector_bound
-- name    : CarbonPricingTraffic.theorem_4_2_price_vector_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:40:53.959755+00:00
-- url     : https://prove2.me/theorems/c953abe7-27e3-57fc-984f-82c9159bf7a3
-- title:
--   Estimate of Theorem 4.2 for arbitrary price vectors and along price rays
-- statement:
--   Let the travel times $\tau$ have a convex potential $\Phi$, let each externality $g_j$ ($j\in J$) be $(\alpha_j,\beta_j)$-smooth, and let $y\in F$ be any feasible flow. Then:
--
--   1. For every price vector $\lambda\in\mathbb R^J_{\ge0}$ and every $x\in\mathrm{WE}(\lambda)$,
--   $$
--   \sum_{j\in J}\lambda_j(1-\beta_j)\,G_j(x)\;\le\;\langle\tau(y),\,y-x\rangle+\sum_{j\in J}\lambda_j\,\alpha_j\,G_j(y).
--   $$
--   2. For every direction $w\in\mathbb R^J_{\ge0}$ and every $\varepsilon>0$ there is $t_0>0$ such that for all $t\ge t_0$ and all $x\in\mathrm{WE}(t\,w)$,
--   $$
--   \sum_{j\in J}w_j(1-\beta_j)\,G_j(x)\;\le\;\sum_{j\in J}w_j\,\alpha_j\,G_j(y)+\varepsilon .
--   $$
--
--   Item 1 is the inequality obtained in the proof of Theorem 4.2 from the variational inequality, the monotonicity of $\tau$ and smoothness. Here it is stated for an arbitrary price vector instead of the specific prices $\lambda_j=(D+1)/((\rho-U)\alpha_jB_j)$. Item 2 is its consequence along a ray of prices: scaling up a fixed direction $w$ eventually makes a $w$-weighted combination of the externalities $\varepsilon$-close to the smoothness bound. This holds for any comparison flow $y$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2 (p. 24): the displayed inequalities, for an arbitrary price vector

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Price-vector version of the estimate in the proof of Theorem 4.2** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2, p. 24,
for an arbitrary price vector). Let `τ` have a convex potential `Φ`, let every `g_j` be
`(α_j, β_j)`-smooth, and let `y` be any feasible flow. Then:
1. for every price vector `λ ≥ 0` and every `x ∈ WE(λ)`,
   `∑_j λ_j (1 − β_j) G_j(x) ≤ ⟨τ(y), y − x⟩ + ∑_j λ_j α_j G_j(y)`;
2. for every direction `w ≥ 0` and every `ε > 0` there is `t₀ > 0` such that every `x ∈ WE(t · w)`
   with `t ≥ t₀` satisfies `∑_j w_j (1 − β_j) G_j(x) ≤ ∑_j w_j α_j G_j(y) + ε`. -/
theorem theorem_4_2_price_vector_bound (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g : J → N.Flow → N.Flow)
    (α β : J → ℝ) (hsm : ∀ j, IsSmooth N (g j) (α j) (β j)) (y : N.Flow) (hy : y ∈ N.feasible) :
    (∀ price : J → ℝ, (∀ j, 0 ≤ price j) → ∀ x ∈ N.WE τ g price,
      ∑ j, price j * (1 - β j) * Inst.totalExt g j x ≤
        ∑ ip, τ y ip * (y ip - x ip) + ∑ j, price j * α j * Inst.totalExt g j y) ∧
    ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ x ∈ N.WE τ g (fun j => t * w j),
        ∑ j, w j * (1 - β j) * Inst.totalExt g j x ≤ ∑ j, w j * α j * Inst.totalExt g j y + ε := by sorry

end CarbonPricingTraffic
