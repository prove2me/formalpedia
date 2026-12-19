-- Prove2me | Theorems.hex_6b.hex_93.Thm_CarbonPricingTraffic_section_7_price_corridor_equilibrium_flow_unique
-- name    : CarbonPricingTraffic.section_7_price_corridor_equilibrium_flow_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:00:27.723509+00:00
-- url     : https://prove2.me/theorems/6b93e8e0-464f-5230-a11a-4497af03543d
-- title:
--   Corridor equilibrium flows are unique
-- statement:
--   This result shows that in a credit market with price floors and ceilings the traffic outcome is determined uniquely, even if the equilibrium prices are not.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$. A corridor equilibrium is a pair $(\lambda,x)$ with $\ell\le\lambda\le h$, $x\in\mathrm{WE}(\tau+\sum_j\lambda_jg_j)$, and for every $j$:
--
--   1. $\lambda_j>\ell_j\ \Rightarrow\ G_j(x)\ge B_j$;
--   2. $\lambda_j<h_j\ \Rightarrow\ G_j(x)\le B_j$.
--
--   If $(\lambda^1,x^1)$ and $(\lambda^2,x^2)$ are corridor equilibria, then
--   $$x^1=x^2,\qquad\text{in particular}\qquad G_j(x^1)=G_j(x^2)\ \text{ for all }j .$$
--
--   For the plain credit market (floor $0$, inactive ceiling) this recovers uniqueness of the market-equilibrium flow under strong monotonicity. It also identifies the limit flow of corridor trial-and-error pricing as the unique corridor-equilibrium flow.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1, p. 25 (strong monotonicity and the total externality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Corridor equilibrium flows are unique** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25, strong monotonicity and the total
externality; Section 5.3, pp. 33–34, market equilibria of credit markets; Section 1, p. 3, emissions
trading for road transport (ETS-II)). Let `τ` be `μ`-strongly monotone on the feasible set, `g_j`
constant emission factors with budgets `B_j`, and `[lo_j, hi_j]` price corridors. If `(λ¹, x¹)` and
`(λ², x²)` are corridor equilibria (prices in the corridors, `x^i ∈ WE(λ^i)`, `G_j(x^i) ≥ B_j` when
`λ^i_j > lo_j`, and `G_j(x^i) ≤ B_j` when `λ^i_j < hi_j`), then `x¹ = x²`; in particular all corridor
equilibria have the same emissions. -/
theorem section_7_price_corridor_equilibrium_flow_unique (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B lo hi : J → ℝ)
    (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (h₁ : ∀ j, lo j ≤ l₁ j ∧ l₁ j ≤ hi j) (h₂ : ∀ j, lo j ≤ l₂ j ∧ l₂ j ≤ hi j)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g) l₂)
    (hup₁ : ∀ j, lo j < l₁ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₁)
    (hdown₁ : ∀ j, l₁ j < hi j → Inst.totalExt (Inst.constExt g) j x₁ ≤ B j)
    (hup₂ : ∀ j, lo j < l₂ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₂)
    (hdown₂ : ∀ j, l₂ j < hi j → Inst.totalExt (Inst.constExt g) j x₂ ≤ B j) :
    x₁ = x₂ ∧ ∀ j, Inst.totalExt (Inst.constExt g) j x₁ = Inst.totalExt (Inst.constExt g) j x₂ := by sorry

end CarbonPricingTraffic
