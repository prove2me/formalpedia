-- Prove2me | Theorems.hex_93.hex_8d.Thm_CarbonPricingTraffic_section_5_3_market_prices_dual_multi
-- name    : CarbonPricingTraffic.section_5_3_market_prices_dual_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:10:28.408781+00:00
-- url     : https://prove2.me/theorems/938d9c7c-0893-5fbf-8772-1268335185ad
-- title:
--   Multi-class market equilibrium prices are the dual maximizers of (P)
-- statement:
--   Let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$. Let the travel time function $\tau$ be continuous with a convex potential $\Phi$, and let $B\in\mathbb R^J$ be strictly feasible: some $y\in F$ has $G_j(y)<B_j$ for all $j$. Define the Lagrangian dual function of the convex program (P) by
--   $$
--   q(\mu)=\min_{z\in F}\Bigl(\Phi(z)+\sum_{j\in J}\mu_jG_j(z)\Bigr)-\sum_{j\in J}\mu_jB_j\qquad(\mu\in\mathbb R^J_{\ge0}).
--   $$
--   Then for every $\lambda\in\mathbb R^J_{\ge0}$ the following are equivalent:
--
--   1. $\lambda$ is a market equilibrium price vector: some $x\in\mathrm{WE}(\lambda)$ satisfies $G_j(x)\le B_j$ and $\lambda_j(G_j(x)-B_j)=0$ for all $j$;
--   2. $\lambda$ maximizes $q$ over $\mathbb R^J_{\ge0}$.
--
--   Market equilibrium prices of several tradable credit markets are thus exactly the optimal dual multipliers of (P). This generalizes the single-class characterization of the market equilibrium prices in Section 5.3 as dual maximizers.
--
--   **Formalization Note.** The minimum over the compact set $F$ is written as `sInf` of the image; it is attained since $\Phi$ is continuous on $F$.
-- source:
--   Multi-class generalization of the dual characterization of market equilibrium prices in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 (Lemma 5.6, pp. 33-34), with the Lagrangian of (P) from Theorem 4.1 (p. 19)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Market equilibrium prices are the dual maximizers, several classes** (multi-class version
of the dual characterization of market equilibrium prices, Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34, with the
Lagrangian of (P) from Theorem 4.1, p. 19). Let `τ` be continuous with a convex potential `Φ`,
let the externalities be constant and let `B` be strictly feasible. With the dual function
`q(λ) = min_{z ∈ F} (Φ(z) + ∑_j λ_j G_j(z)) - ∑_j λ_j B_j`, a price vector `λ ≥ 0` is a market
equilibrium price vector if and only if it maximizes `q` over `ℝ^J_{≥0}`. -/
theorem section_5_3_market_prices_dual_multi (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects (Inst.constExt g0) B y) (price : J → ℝ)
    (hp : ∀ j, 0 ≤ price j) :
    (∃ x ∈ N.WE τ (Inst.constExt g0) price, N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0) ↔
      ∀ μ : J → ℝ, (∀ j, 0 ≤ μ j) →
        sInf ((fun z => Φ z + ∑ j, μ j * Inst.totalExt (Inst.constExt g0) j z) '' N.feasible) -
            ∑ j, μ j * B j ≤
          sInf ((fun z => Φ z + ∑ j, price j * Inst.totalExt (Inst.constExt g0) j z) ''
            N.feasible) - ∑ j, price j * B j := by sorry

end CarbonPricingTraffic
