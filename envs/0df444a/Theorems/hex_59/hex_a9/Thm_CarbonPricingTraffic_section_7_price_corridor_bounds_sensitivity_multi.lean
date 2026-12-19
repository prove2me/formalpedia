-- Prove2me | Theorems.hex_59.hex_a9.Thm_CarbonPricingTraffic_section_7_price_corridor_bounds_sensitivity_multi
-- name    : CarbonPricingTraffic.section_7_price_corridor_bounds_sensitivity_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:01:19.308688+00:00
-- url     : https://prove2.me/theorems/59a9d75f-2acc-54df-a976-a812008afa7e
-- title:
--   Multi-pollutant corridor flows are Lipschitz in the corridor bounds
-- statement:
--   This result measures how much the traffic outcome of a multi-pollutant credit market with price floors and ceilings can change when the corridors are moved while the budgets stay fixed.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$ and total emissions $G_j(z)=\sum_pg_{j,p}z_p$. Fix budgets $B$.
--
--   For a corridor family $[\ell_j,h_j]$, a corridor equilibrium is a pair $(\lambda,x)$ with:
--
--   1. $\ell\le\lambda\le h$ and $x\in\mathrm{WE}(\tau+\sum_j\lambda_jg_j)$;
--   2. $G_j(x)\ge B_j$ whenever $\lambda_j>\ell_j$;
--   3. $G_j(x)\le B_j$ whenever $\lambda_j<h_j$.
--
--   Let $(\lambda^1,x^1)$ be a corridor equilibrium for the corridors $[\ell^1_j,h^1_j]$ and $(\lambda^2,x^2)$ one for $[\ell^2_j,h^2_j]$, both for the same budgets $B$. Put $\delta_j=\max\{|\ell^2_j-\ell^1_j|,\ |h^2_j-h^1_j|\}$. Then
--   $$\mu\,\|x^2-x^1\|^2\ \le\ \sum_{j\in J}\delta_j\,\bigl|G_j(x^2)-G_j(x^1)\bigr| .$$
--
--   Since $|G_j(x^2)-G_j(x^1)|\le\|g_j\|\,\|x^2-x^1\|$, this gives the Lipschitz bound $\mu\|x^2-x^1\|\le\sum_j\delta_j\|g_j\|$. The corridor-equilibrium flow, and hence every emission level, therefore moves at most linearly in the corridor bounds. In particular, identical corridors give identical flows.
--
--   **Formalization Note.** The corridor bounds and prices are arbitrary real vectors subject only to $\ell^k\le\lambda^k\le h^k$. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1, p. 25 (strong monotonicity and the total externality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant corridors with fixed budgets: moving the corridor bounds by `δ_j = max |Δlo_j| |Δhi_j|` moves the corridor-equilibrium flow by `μ‖Δx‖² ≤ Σ_j δ_j |ΔG_j|`. -/
theorem section_7_price_corridor_bounds_sensitivity_multi (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B lo₁ hi₁ lo₂ hi₂ : J → ℝ)
    (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (h₁ : ∀ j, lo₁ j ≤ l₁ j ∧ l₁ j ≤ hi₁ j) (h₂ : ∀ j, lo₂ j ≤ l₂ j ∧ l₂ j ≤ hi₂ j)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g) l₂)
    (hup₁ : ∀ j, lo₁ j < l₁ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₁)
    (hdown₁ : ∀ j, l₁ j < hi₁ j → Inst.totalExt (Inst.constExt g) j x₁ ≤ B j)
    (hup₂ : ∀ j, lo₂ j < l₂ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₂)
    (hdown₂ : ∀ j, l₂ j < hi₂ j → Inst.totalExt (Inst.constExt g) j x₂ ≤ B j) :
    μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤
      ∑ j, max |lo₂ j - lo₁ j| |hi₂ j - hi₁ j| *
        |Inst.totalExt (Inst.constExt g) j x₂ - Inst.totalExt (Inst.constExt g) j x₁| := by sorry

end CarbonPricingTraffic
