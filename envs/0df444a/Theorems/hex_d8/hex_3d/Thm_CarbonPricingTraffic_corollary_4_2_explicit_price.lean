-- Prove2me | Theorems.hex_d8.hex_3d.Thm_CarbonPricingTraffic_corollary_4_2_explicit_price
-- name    : CarbonPricingTraffic.corollary_4_2_explicit_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:22:57.308568+00:00
-- url     : https://prove2.me/theorems/d83d5711-f40e-553a-ab5e-8781a34c1633
-- title:
--   Homogeneous potentials: explicit prices strictly implement $\rho B$ for every $\rho>U$
-- statement:
--   Let the travel times $\tau$ have a convex potential $\Phi$. For each externality class $j\in J$, let $g_j\ge0$ on $F$ have a convex potential $\Psi_j$ that is positively homogeneous of degree $\kappa_j\ge0$, i.e. $\Psi_j(sx)=s^{\kappa_j}\Psi_j(x)$ for $s>0$ and $x\ge0$.
--
--   Let $y\in F$ strictly respect a budget vector $B\ge0$, i.e. $G_j(y)<B_j$ for all $j$, and set
--   $$
--   U=\sum_{j\in J}\frac{G_j(y)}{B_j}.
--   $$
--   Then for every $\rho>U$ the budget vector $\rho\cdot B=(\rho B_j)_{j}$ is **strictly implementable**: there is a price vector $\lambda\ge0$ with $\mathrm{WE}(\lambda)\ne\emptyset$, and every $x\in\mathrm{WE}(\lambda)$ satisfies $G_j(x)\le\rho B_j$ for all $j$.
--
--   In particular, with a single externality class we have $U<1$, so $\rho=1$ is allowed, and **every strictly feasible budget is strictly implementable**. This strengthens Corollary 4.2(1), which asserts only implementability (some equilibrium respects $B$), when $\tau$ has a convex potential. The prices are the explicit ones of Theorem 4.2, $\lambda_j=(D+1)/((\rho-U)\alpha_jB_j)$, where $D=\max_{x\in F}\langle\tau(y),y-x\rangle$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.2 (p. 24) combined with the smoothness step in the proof of Corollary 4.2 (p. 22)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Homogeneous potentials: explicit prices strictly implement `ρ · B`** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.2, p. 24, combined
with the smoothness step of the proof of Corollary 4.2, p. 22). Let `τ` have a convex potential `Φ`,
and let each `g_j ≥ 0` (on `F`) have a convex potential `Ψ_j` that is positively homogeneous of degree
`κ_j ≥ 0`. Let `y` be a feasible flow strictly respecting a budget `B ≥ 0`, and let
`U = ∑_j G_j(y)/B_j`. Then for every `ρ > U` the budget `ρ · B` is strictly implementable. In
particular, for a single externality class (`U < 1`), every strictly feasible budget `B` is itself
strictly implementable. -/
theorem corollary_4_2_explicit_price (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ∀ x ∈ N.feasible, ∀ ip, 0 ≤ g j x ip)
    (Ψ : J → N.Flow → ℝ) (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j)
    (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j)) (hhom : ∀ j, PosHomogeneous (Ψ j) (κ j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) (ρ : ℝ) (hρ : ∑ j, Inst.totalExt g j y / B j < ρ) :
    N.StrictlyImplementable τ g (fun j => ρ * B j) := by sorry

end CarbonPricingTraffic
