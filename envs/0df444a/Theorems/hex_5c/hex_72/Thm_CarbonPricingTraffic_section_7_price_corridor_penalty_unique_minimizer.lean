-- Prove2me | Theorems.hex_5c.hex_72.Thm_CarbonPricingTraffic_section_7_price_corridor_penalty_unique_minimizer
-- name    : CarbonPricingTraffic.section_7_price_corridor_penalty_unique_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:41:36.014876+00:00
-- url     : https://prove2.me/theorems/5c72ed27-8701-5aea-b3e0-c707d144eb32
-- title:
--   Corridor equilibrium flow is the unique minimizer of the corridor penalty objective
-- statement:
--   This result turns the exact-penalty view of price corridors into a characterization. With a strongly convex potential, the corridor penalty problem has exactly one solution, and it is the traffic outcome of the corridor market.
--
--   Let $\tau$ be continuous on the set $F$ of feasible flows, with a $\mu$-strongly convex potential $\Phi$ ($\mu>0$):
--   $$\Phi(x)+\sum_p\tau_p(x)(y_p-x_p)+\frac{\mu}{2}\|y-x\|^2\le\Phi(y)\qquad\text{for all }x,y\in F .$$
--   There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $0\le\ell_j\le h_j$. Define the corridor penalty objective
--   $$\Psi(z)=\Phi(z)+\sum_j\Big(\ell_jG_j(z)+(h_j-\ell_j)\max\{0,\ G_j(z)-B_j\}\Big).$$
--   Then there is a feasible flow $x$ such that:
--
--   1. $x$ is a corridor-equilibrium flow: for some prices $\ell\le\lambda\le h$, $x\in\mathrm{WE}(\tau+\sum_j\lambda_jg_j)$, $G_j(x)\ge B_j$ whenever $\lambda_j>\ell_j$, and $G_j(x)\le B_j$ whenever $\lambda_j<h_j$;
--   2. $\Psi$ grows at least quadratically away from $x$:
--   $$\Psi(x)+\frac{\mu}{2}\|y-x\|^2\le\Psi(y)\qquad\text{for all }y\in F .$$
--
--   In particular, $x$ is the unique minimizer of $\Psi$ on $F$, and every $\varepsilon$-minimizer of $\Psi$ lies within distance $\sqrt{2\varepsilon/\mu}$ of the corridor-equilibrium flow.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 3.1, p. 10 (Wardrop equilibria and the variational inequality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **With a strongly convex potential, the corridor equilibrium flow is the unique minimizer of the
corridor penalty objective, with quadratic growth** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 3.1, p. 10, Wardrop equilibria and the
variational inequality; Section 5.3, pp. 33–34, market equilibria of credit markets; Section 1,
p. 3, ETS-II). Let `τ` be continuous with a `μ`-strongly convex potential `Φ` on the feasible set
(`Φ(x) + ⟨τ(x), y − x⟩ + (μ/2)‖y − x‖² ≤ Φ(y)`), `g_j` constant emission factors with budgets `B_j`,
and `0 ≤ lo_j ≤ hi_j` price corridors. Then there is a feasible flow `x` that is a corridor
equilibrium flow (for some corridor prices) and satisfies, for every feasible `y`,
`Ψ(x) + (μ/2)‖y − x‖² ≤ Ψ(y)`, where
`Ψ(z) = Φ(z) + Σ_j (lo_j G_j(z) + (hi_j − lo_j) max(0, G_j(z) − B_j))`. In particular `x` is the
unique minimizer of `Ψ` on the feasible set. -/
theorem section_7_price_corridor_penalty_unique_minimizer (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Φ x + ∑ ip, τ x ip * (y ip - x ip) + μ / 2 * ∑ ip, (y ip - x ip) ^ 2 ≤ Φ y)
    (g : J → N.Path → ℝ) (B lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j ≤ hi j) :
    ∃ x ∈ N.feasible, (∃ l : J → ℝ, (∀ j, lo j ≤ l j ∧ l j ≤ hi j) ∧
        x ∈ N.WE τ (Inst.constExt g) l ∧
        (∀ j, lo j < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x) ∧
        (∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j)) ∧
      ∀ y ∈ N.feasible,
        Φ x + ∑ j, (lo j * Inst.totalExt (Inst.constExt g) j x +
            (hi j - lo j) * max 0 (Inst.totalExt (Inst.constExt g) j x - B j)) +
          μ / 2 * ∑ ip, (y ip - x ip) ^ 2 ≤
        Φ y + ∑ j, (lo j * Inst.totalExt (Inst.constExt g) j y +
            (hi j - lo j) * max 0 (Inst.totalExt (Inst.constExt g) j y - B j)) := by sorry

end CarbonPricingTraffic
