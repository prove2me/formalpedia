-- Prove2me | Theorems.hex_d3.hex_6d.Thm_CarbonPricingTraffic_section_7_price_corridor_exact_penalty
-- name    : CarbonPricingTraffic.section_7_price_corridor_exact_penalty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:17:49.318652+00:00
-- url     : https://prove2.me/theorems/d36d0be0-e15a-521f-84e1-cb7235cd798e
-- title:
--   A price corridor is an exact penalty on excess emissions
-- statement:
--   This result gives an optimization interpretation of credit markets with price floors and ceilings. The floor acts as a fixed per-unit charge, and the ceiling turns the hard budget into an exact penalty on excess emissions.
--
--   Let $\tau$ have a convex potential $\Phi$ on the set $F$ of feasible flows, in the sense of the first-order inequality
--   $$\Phi(x)+\sum_{p}\tau_p(x)\,(y_p-x_p)\le\Phi(y)\qquad\text{for all }x,y\in F .$$
--   There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$. Let $(\lambda,x)$ be a corridor equilibrium: $\ell\le\lambda\le h$, $x\in\mathrm{WE}(\tau+\sum_j\lambda_jg_j)$, and for every $j$, $G_j(x)\ge B_j$ if $\lambda_j>\ell_j$ and $G_j(x)\le B_j$ if $\lambda_j<h_j$. Then $x$ minimizes
--   $$\Psi(z)=\Phi(z)+\sum_j\Big(\ell_j\,G_j(z)+(h_j-\ell_j)\max\{0,\ G_j(z)-B_j\}\Big)$$
--   over all feasible flows $z\in F$.
--
--   In words: with a price corridor, the traffic outcome is what a planner would choose who charges the floor price on all emissions and an additional $h_j-\ell_j$ per unit of emissions above the budget. Letting $h_j\to\infty$ recovers the hard budget constraint of the plain credit market.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 3.1, p. 10 (Wardrop equilibria and the variational inequality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A price corridor is an exact penalty: corridor equilibria minimize the potential plus floor
charges plus a ceiling penalty on excess emissions** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 3.1, p. 10, Wardrop equilibria and the
variational inequality; Section 5.3, pp. 33–34, market equilibria of credit markets; Section 1,
p. 3, ETS-II). Let `Φ` be a convex potential of `τ` on the feasible set (first-order inequality
`Φ(x) + ⟨τ(x), y − x⟩ ≤ Φ(y)`), `g_j` constant emission factors with budgets `B_j`, and
`[lo_j, hi_j]` price corridors. If `(λ, x)` is a corridor equilibrium (`lo ≤ λ ≤ hi`,
`x ∈ WE(τ + Σ_j λ_j g_j)`, `G_j(x) ≥ B_j` when `λ_j > lo_j`, `G_j(x) ≤ B_j` when `λ_j < hi_j`), then
`x` minimizes `Φ(z) + Σ_j (lo_j G_j(z) + (hi_j − lo_j) max(0, G_j(z) − B_j))` over all feasible
flows `z`. -/
theorem section_7_price_corridor_exact_penalty (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, Φ x + ∑ ip, τ x ip * (y ip - x ip) ≤ Φ y)
    (g : J → N.Path → ℝ) (B lo hi : J → ℝ) (l : J → ℝ) (x : N.Flow)
    (hl : ∀ j, lo j ≤ l j ∧ l j ≤ hi j)
    (hx : x ∈ N.WE τ (Inst.constExt g) l)
    (hup : ∀ j, lo j < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x)
    (hdown : ∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j) :
    ∀ y ∈ N.feasible,
      Φ x + ∑ j, (lo j * Inst.totalExt (Inst.constExt g) j x +
          (hi j - lo j) * max 0 (Inst.totalExt (Inst.constExt g) j x - B j)) ≤
        Φ y + ∑ j, (lo j * Inst.totalExt (Inst.constExt g) j y +
          (hi j - lo j) * max 0 (Inst.totalExt (Inst.constExt g) j y - B j)) := by sorry

end CarbonPricingTraffic
