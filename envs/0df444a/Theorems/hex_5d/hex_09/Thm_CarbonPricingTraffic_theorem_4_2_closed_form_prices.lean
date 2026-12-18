-- Prove2me | Theorems.hex_5d.hex_09.Thm_CarbonPricingTraffic_theorem_4_2_closed_form_prices
-- name    : CarbonPricingTraffic.theorem_4_2_closed_form_prices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:20:04.053981+00:00
-- url     : https://prove2.me/theorems/5d09c835-7836-5b02-9aef-5bb4e7d455c5
-- title:
--   Theorem 4.2 with closed-form prices via shortest paths
-- statement:
--   Let the travel times $\tau$ be continuous on $F$ with a convex potential, and let each externality $g_j$ be continuous on $F$ and $(\alpha_j,\beta_j)$-smooth. Let $y\in F$ strictly respect a budget $B\ge0$, let $U=\sum_jG_j(y)/B_j<\rho$, and put
--   $$
--   D=\langle\tau(y),y\rangle-\sum_{i}d_i\cdot\min_{p\in P_i}\tau_{i,p}(y),\qquad \lambda_j=\frac{D+1}{(\rho-U)\,\alpha_j\,B_j}.
--   $$
--   Then:
--   1. $\lambda\ge0$;
--   2. $\mathrm{WE}(\lambda)\ne\emptyset$;
--   3. every $x\in\mathrm{WE}(\lambda)$ satisfies $G_j(x)\le\rho\,\frac{\alpha_j}{1-\beta_j}\,B_j$ for all $j$.
--
--   This is Theorem 4.2 (for continuous smooth externalities, which need no potential) with fully explicit prices. The linear program of the theorem, $D=\max_{x\in F}\langle\tau(y),y-x\rangle$, is solved in closed form by one shortest-path computation per commodity with respect to the fixed travel times $\tau(y)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.2 and its proof (p. 24)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Closed-form implementing prices** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Theorem 4.2 and its proof, p. 24, with the constant `D` in
closed form). Let `τ` be continuous on `F` with a convex potential, let every `g_j` be continuous on
`F` and `(α_j, β_j)`-smooth, let `y` be a feasible flow strictly respecting `B ≥ 0`,
`U = ∑_j G_j(y)/B_j < ρ`, and
`D = ⟨τ(y), y⟩ − ∑_i d_i · min_{p ∈ P_i} τ_{i,p}(y)`.
Then the prices `λ_j = (D + 1)/((ρ − U) α_j B_j)` are nonnegative, `WE(λ)` is nonempty, and every
`x ∈ WE(λ)` respects `(ρ α_j/(1 − β_j) B_j)_j`. -/
theorem theorem_4_2_closed_form_prices (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (hτ : ContinuousOn τ N.feasible)
    (g : J → N.Flow → N.Flow) (hg : ∀ j, ContinuousOn (g j) N.feasible)
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) (ρ : ℝ)
    (hρ : ∑ j, Inst.totalExt g j y / B j < ρ) :
    (∀ j, 0 ≤ (∑ ip, τ y ip * y ip - ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
        (fun p : N.P i => τ y ⟨i, p⟩) + 1) / ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)) ∧
    (N.WE τ g (fun j => (∑ ip, τ y ip * y ip - ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
        (fun p : N.P i => τ y ⟨i, p⟩) + 1) /
          ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j))).Nonempty ∧
    ∀ x ∈ N.WE τ g (fun j => (∑ ip, τ y ip * y ip - ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
        (fun p : N.P i => τ y ⟨i, p⟩) + 1) / ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)),
      N.Respects g (fun j => ρ * (α j / (1 - β j)) * B j) x := by sorry

end CarbonPricingTraffic
