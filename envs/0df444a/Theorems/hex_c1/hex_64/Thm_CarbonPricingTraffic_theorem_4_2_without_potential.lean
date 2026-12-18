-- Prove2me | Theorems.hex_c1.hex_64.Thm_CarbonPricingTraffic_theorem_4_2_without_potential
-- name    : CarbonPricingTraffic.theorem_4_2_without_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:44:25.080155+00:00
-- url     : https://prove2.me/theorems/c164de8c-d8d7-5c62-bd5b-2051a30999d1
-- title:
--   Theorem 4.2 for continuous smooth externalities without potentials
-- statement:
--   Theorem 4.2 assumes that both the travel times and the externalities have convex potentials. For the strict-implementability conclusion, however, the externalities need no potential.
--
--   Let the travel times $\tau$ be continuous on $F$ with a convex potential $\Phi$. For each $j\in J$, let the externality $g_j$ be continuous on $F$ and $(\alpha_j,\beta_j)$-smooth. Let $y\in F$ strictly respect a budget vector $B\ge0$, let
--   $$
--   U=\sum_{j\in J}\frac{G_j(y)}{B_j},\qquad\rho>U,\qquad D=\max_{x\in F}\langle\tau(y),y-x\rangle,
--   $$
--   and define the prices
--   $$
--   \lambda_j=\frac{D+1}{(\rho-U)\,\alpha_j\,B_j}\qquad(j\in J).
--   $$
--   Then:
--   1. $\lambda_j\ge0$ for all $j$;
--   2. $\mathrm{WE}(\lambda)\ne\emptyset$;
--   3. every $x\in\mathrm{WE}(\lambda)$ satisfies $G_j(x)\le\rho\,\frac{\alpha_j}{1-\beta_j}\,B_j$ for all $j$;
--   4. in particular, $B'=\big(\rho\,\frac{\alpha_j}{1-\beta_j}B_j\big)_j$ is strictly implementable.
--
--   Only the last part of Theorem 4.2, that a corresponding equilibrium can be computed by convex optimisation, uses potentials of the externalities. The prices themselves come from one linear program and remain valid for any continuous smooth externalities, e.g. non-integrable, asymmetric ones.
--
--   **Formalization Note.** $D$ is written as the supremum of $x\mapsto\langle\tau(y),y-x\rangle$ over $F$; it is a maximum because $F$ is compact.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.2 and its proof (p. 24); existence of equilibria by Lemma 3.1 (p. 10)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Theorem 4.2 without a potential for the externalities** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.2 and its proof, p. 24). The
strict-implementability part of Theorem 4.2 does not need potentials for the externalities: it
suffices that they are continuous and smooth. Let `τ` be continuous on `F` with a convex potential
`Φ`, let every `g_j` be continuous on `F` and `(α_j, β_j)`-smooth, let `y` be a feasible flow strictly
respecting a budget `B ≥ 0`, let `U = ∑_j G_j(y)/B_j` and `ρ > U`. With
`D = max_{x ∈ F} ⟨τ(y), y − x⟩` (written `sSup` of the image of `F`), the prices
`λ_j = (D + 1)/((ρ − U) α_j B_j)` are nonnegative, `WE(λ)` is nonempty, and every `x ∈ WE(λ)` respects
`B' = (ρ α_j/(1 − β_j) B_j)_j`; in particular `B'` is strictly implementable. -/
theorem theorem_4_2_without_potential (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (hτ : ContinuousOn τ N.feasible)
    (g : J → N.Flow → N.Flow) (hg : ∀ j, ContinuousOn (g j) N.feasible)
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) (ρ : ℝ)
    (hρ : ∑ j, Inst.totalExt g j y / B j < ρ) :
    (∀ j, 0 ≤ (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)) ∧
    (N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j))).Nonempty ∧
    (∀ x ∈ N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)),
      N.Respects g (fun j => ρ * (α j / (1 - β j)) * B j) x) ∧
    N.StrictlyImplementable τ g (fun j => ρ * (α j / (1 - β j)) * B j) := by sorry

end CarbonPricingTraffic
