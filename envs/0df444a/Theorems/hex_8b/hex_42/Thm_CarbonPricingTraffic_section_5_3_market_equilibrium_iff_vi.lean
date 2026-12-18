-- Prove2me | Theorems.hex_8b.hex_42.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_vi
-- name    : CarbonPricingTraffic.section_5_3_market_equilibrium_iff_vi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:29:36.175062+00:00
-- url     : https://prove2.me/theorems/8b42f3e9-d723-590a-8afb-77b7c3f57d33
-- title:
--   Market equilibria are the budget-constrained Wardrop equilibria (arbitrary travel times)
-- statement:
--   Let the travel times $\tau:\mathbb R^{\mathcal P}\to\mathbb R^{\mathcal P}$ be **arbitrary**, let the externality functions be constant, $g_{i,p,j}(x)=g^0_{i,p,j}$, for a finite set $J$ of classes, and let $B\in\mathbb R^J$. For a flow $x$, the following are equivalent.
--
--   1. **Market equilibrium.** There are prices $\lambda\in\mathbb R^J_{\ge0}$ such that $x\in\mathrm{WE}(\lambda)$, $G_j(x)\le B_j$ for all $j$, and
--   $$\lambda_j\bigl(G_j(x)-B_j\bigr)=0\qquad\text{for all }j\in J.$$
--   2. **Budget-constrained variational inequality.** $x$ is feasible, $G_j(x)\le B_j$ for all $j$, and
--   $$\langle\tau(x),\,y-x\rangle\ge0\qquad\text{for every feasible }y\text{ with }G_j(y)\le B_j\text{ for all }j.$$
--
--   Section 5.3 characterizes market equilibria of tradable credit schemes as the optimal solutions of the convex program (P), $\min\Phi(x)$ subject to $x\in F$ and $G(x)\le B$, when $\tau$ has a convex potential $\Phi$. This result removes the potential. Market equilibria are exactly the equilibria of the traffic game restricted to the budget-feasible flows, i.e., solutions of the variational inequality over $\{x\in F:G(x)\le B\}$, for any travel-time function. The equilibrium prices are the multipliers of the budget constraints.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes as optimal solutions of (P)); generalized to arbitrary travel times via the variational inequality

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Market equilibria are exactly the solutions of the budget-constrained variational
inequality, for arbitrary travel times** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing
in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34, where market equilibria are
characterized as optimal solutions of the convex program (P) when `τ` has a convex potential; here
no potential, monotonicity or continuity is assumed). Let the externalities be constant,
`g_{i,p,j} = g0 j (i,p)`, and let `B ∈ ℝ^J`. A flow `x` admits prices `λ ≥ 0` with `x ∈ WE(λ)`,
`G_j(x) ≤ B_j` and `λ_j (G_j(x) − B_j) = 0` for all `j` if and only if `x` is feasible, respects
`B`, and solves the variational inequality `⟨τ(x), y − x⟩ ≥ 0` for all feasible `y` respecting
`B`. -/
theorem section_5_3_market_equilibrium_iff_vi (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (B : J → ℝ) (x : N.Flow) :
    (∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ x ∈ N.WE τ (Inst.constExt g0) price ∧
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0) ↔
      (x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x ∧
        ∀ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y →
          ∑ ip, τ x ip * x ip ≤ ∑ ip, τ x ip * y ip) := by sorry

end CarbonPricingTraffic
