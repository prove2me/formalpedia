-- Prove2me | Theorems.hex_8d.hex_c8.Thm_CarbonPricingTraffic_section_5_3_market_price_sensitivity
-- name    : CarbonPricingTraffic.section_5_3_market_price_sensitivity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:25:46.607856+00:00
-- url     : https://prove2.me/theorems/8dc85082-4048-5d45-810e-c05c9a16dfa6
-- title:
--   Market prices are marginal values of credits and decrease in the budget
-- statement:
--   Let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$, and let the travel time function $\tau$ have a convex potential $\Phi$. Let $(x,\lambda)$ be a market equilibrium for the budget vector $B$: $\lambda\in\mathbb R^J_{\ge0}$, $x\in\mathrm{WE}(\lambda)$, $G_j(x)\le B_j$, and $\lambda_j(G_j(x)-B_j)=0$ for all $j$. Then:
--
--   1. **Marginal value of credits.** For every budget vector $B'$ and every feasible flow $x'$ respecting $B'$,
--   $$
--   \Phi(x)-\sum_{j\in J}\lambda_j\,(B'_j-B_j)\;\le\;\Phi(x').
--   $$
--   In particular, $-\lambda$ is a subgradient at $B$ of the optimal value $B\mapsto\min\{\Phi(x): x\in F,\ G(x)\le B\}$ of the convex program (P).
--   2. **Monotonicity in the budget.** If $(x',\lambda')$ is a market equilibrium for $B'$, then
--   $$
--   \sum_{j\in J}(\lambda'_j-\lambda_j)(B'_j-B_j)\le0 .
--   $$
--   For a single class, issuing more credits ($B'>B$) can therefore only lower the market equilibrium price ($\lambda'\le\lambda$).
--
--   This gives the economic meaning of the market equilibrium price of a tradable credit scheme (Section 5.3): it is the marginal reduction in the potential $\Phi$ per additional unit of credit.
-- source:
--   Sensitivity analysis of the convex program (P) at market equilibria; Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 (tradable credit schemes, pp. 33-34) and Theorem 4.1 (p. 19)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Market prices as marginal values of the budget** (sensitivity of the convex program (P) at
a market equilibrium, Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34, with the Lagrangian of (P) from Theorem 4.1,
p. 19). Let `τ` have a convex potential `Φ` and let the externalities be constant. Let `(x, λ)` be
a market equilibrium for the budget `B`. Then
1. for every budget `B'` and every feasible `x'` respecting `B'`:
   `Φ(x) - ∑_j λ_j (B'_j - B_j) ≤ Φ(x')`;
2. if `(x', λ')` is a market equilibrium for `B'`, then `∑_j (λ'_j - λ_j)(B'_j - B_j) ≤ 0`
   (market prices are monotonically decreasing in the budget). -/
theorem section_5_3_market_price_sensitivity (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (B B' : J → ℝ) (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) (x : N.Flow)
    (hx : x ∈ N.WE τ (Inst.constExt g0) l) (hxB : N.Respects (Inst.constExt g0) B x)
    (hxs : ∀ j, l j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0) :
    (∀ x' ∈ N.feasible, N.Respects (Inst.constExt g0) B' x' →
      Φ x - ∑ j, l j * (B' j - B j) ≤ Φ x') ∧
    (∀ (l' : J → ℝ) (x' : N.Flow), (∀ j, 0 ≤ l' j) → x' ∈ N.WE τ (Inst.constExt g0) l' →
      N.Respects (Inst.constExt g0) B' x' →
      (∀ j, l' j * (Inst.totalExt (Inst.constExt g0) j x' - B' j) = 0) →
      ∑ j, (l' j - l j) * (B' j - B j) ≤ 0) := by sorry

end CarbonPricingTraffic
