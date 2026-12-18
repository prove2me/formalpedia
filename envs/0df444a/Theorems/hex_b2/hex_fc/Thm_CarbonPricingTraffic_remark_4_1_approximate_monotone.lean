-- Prove2me | Theorems.hex_b2.hex_fc.Thm_CarbonPricingTraffic_remark_4_1_approximate_monotone
-- name    : CarbonPricingTraffic.remark_4_1_approximate_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:06:03.764288+00:00
-- url     : https://prove2.me/theorems/b2fc27cc-08a0-547b-922d-d7d130292748
-- title:
--   Remark 4.1, non-constant externalities: the weighted total externality grows by at most $d+1$ along a price ray
-- statement:
--   Consider a traffic network with a finite set $J$ of externality classes. Let the travel times $\tau$ have a convex potential $\Phi$, and let each externality function $g_j$ have a convex potential $\Psi_j$ with
--   $$
--   \Psi_j(x)\le G_j(x)\le(d+1)\,\Psi_j(x)\qquad(x\in F)
--   $$
--   for a common $d\ge0$ (as for separable polynomial externalities of degree at most $d$). Fix weights $w\in\mathbb R^J_{\ge0}$ and write $\tilde G(x)=\sum_j w_jG_j(x)$ for the weighted total externality. If $0\le\alpha_1<\alpha_2$, $x_1\in\mathrm{WE}(\alpha_1w)$ and $x_2\in\mathrm{WE}(\alpha_2w)$, then
--   $$
--   \tilde G(x_2)\ \le\ (d+1)\,\tilde G(x_1).
--   $$
--
--   Remark 4.1 of the source shows that for constant externalities $\tilde G$ is nonincreasing when the price vector is scaled along $w$. This statement quantifies how much $\tilde G$ can increase for non-constant (e.g. polynomial) externalities: at most by the factor $d+1$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Remark 4.1 (p. 25) and the sandwich in the proof of Corollary 4.3 (p. 24)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Remark 4.1 with approximate monotonicity of the weighted total externality** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: Remark 4.1, p. 25,
combined with the sandwich `Ψ_j ≤ G_j ≤ (d_j + 1) Ψ_j` of the proof of Corollary 4.3, p. 24). Let `τ` have
a convex potential `Φ`, let each externality `g_j` have a convex potential `Ψ_j` with
`Ψ_j ≤ G_j ≤ (d + 1) Ψ_j` on `F` for a common `d ≥ 0`, and let `w ≥ 0`. For `0 ≤ α₁ < α₂` and
equilibria `x₁ ∈ WE(α₁ w)`, `x₂ ∈ WE(α₂ w)` the weighted total externality `G̃ = ∑_j w_j G_j` satisfies
`G̃(x₂) ≤ (d + 1) G̃(x₁)`. -/
theorem remark_4_1_approximate_monotone (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g : J → N.Flow → N.Flow)
    (Ψ : J → N.Flow → ℝ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j)) (d : ℝ) (hd : 0 ≤ d)
    (hsand : ∀ j, ∀ x ∈ N.feasible, Ψ j x ≤ Inst.totalExt g j x ∧
      Inst.totalExt g j x ≤ (d + 1) * Ψ j x)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (α₁ α₂ : ℝ) (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ g (α₁ • w)) (hx₂ : x₂ ∈ N.WE τ g (α₂ • w)) :
    ∑ j, w j * Inst.totalExt g j x₂ ≤ (d + 1) * ∑ j, w j * Inst.totalExt g j x₁ := by sorry

end CarbonPricingTraffic
