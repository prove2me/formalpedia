-- Prove2me | Theorems.hex_8f.hex_65.Thm_CarbonPricingTraffic_section_5_3_market_prices_convex_multi
-- name    : CarbonPricingTraffic.section_5_3_market_prices_convex_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:04:59.890339+00:00
-- url     : https://prove2.me/theorems/8f655c98-970a-5fd4-943f-a8bfd6053522
-- title:
--   Multi-class market equilibrium prices form a convex set
-- statement:
--   Let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$, and let $B\in\mathbb R^J$ be a budget vector. Let the travel time function $\tau$ have a convex potential $\Phi$. A *market equilibrium* is a pair $(x,\lambda)$ with $\lambda\in\mathbb R^J_{\ge0}$, $x\in\mathrm{WE}(\lambda)$, and, for all $j$,
--   $$
--   G_j(x)\le B_j,\qquad\lambda_j\bigl(G_j(x)-B_j\bigr)=0 .
--   $$
--   Then:
--
--   1. **Interchangeability.** If $(x_1,\lambda^1)$ and $(x_2,\lambda^2)$ are market equilibria, then $(x_1,\lambda^2)$ is a market equilibrium as well, and $\Phi(x_1)=\Phi(x_2)$.
--   2. **Convexity.** The set of market equilibrium price vectors $\lambda\in\mathbb R^J_{\ge0}$ is convex.
--
--   For a single class, Lemma 5.6 shows that the market equilibrium prices form an interval. This statement extends the convexity to several credit markets. It also shows that the equilibrium flow can be fixed independently of the chosen equilibrium prices.
--
--   **Formalization Note.** Constant externalities are `Inst.constExt g0`; convex potentials are as in Definition 4.1 (`IsConvexPotential`).
-- source:
--   Multi-class generalization of Lemma 5.6 (interval of market equilibrium prices) in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33-34, via Proposition 4.1 (p. 19)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Convexity of the market equilibrium prices for several classes** (multi-class version of
the interval structure in Lemma 5.6, Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34, using Proposition 4.1, p. 19). Let
`τ` have a convex potential `Φ` and let the externalities be constant. Then:
1. market equilibrium flows are interchangeable: if `(x₁, λ¹)` and `(x₂, λ²)` are market
   equilibria, then `(x₁, λ²)` is a market equilibrium as well, and `Φ(x₁) = Φ(x₂)`;
2. the set of market equilibrium price vectors is convex. -/
theorem section_5_3_market_prices_convex_multi (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (B : J → ℝ) :
    (∀ (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow), (∀ j, 0 ≤ l₁ j) → (∀ j, 0 ≤ l₂ j) →
      x₁ ∈ N.WE τ (Inst.constExt g0) l₁ → N.Respects (Inst.constExt g0) B x₁ →
      (∀ j, l₁ j * (Inst.totalExt (Inst.constExt g0) j x₁ - B j) = 0) →
      x₂ ∈ N.WE τ (Inst.constExt g0) l₂ → N.Respects (Inst.constExt g0) B x₂ →
      (∀ j, l₂ j * (Inst.totalExt (Inst.constExt g0) j x₂ - B j) = 0) →
      x₁ ∈ N.WE τ (Inst.constExt g0) l₂ ∧
        (∀ j, l₂ j * (Inst.totalExt (Inst.constExt g0) j x₁ - B j) = 0) ∧ Φ x₁ = Φ x₂) ∧
    Convex ℝ {price : J → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) price,
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0} := by sorry

end CarbonPricingTraffic
