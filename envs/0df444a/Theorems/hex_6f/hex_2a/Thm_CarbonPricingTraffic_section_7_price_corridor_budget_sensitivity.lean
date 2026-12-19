-- Prove2me | Theorems.hex_6f.hex_2a.Thm_CarbonPricingTraffic_section_7_price_corridor_budget_sensitivity
-- name    : CarbonPricingTraffic.section_7_price_corridor_budget_sensitivity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:49:11.260504+00:00
-- url     : https://prove2.me/theorems/6f2acfe8-f317-56a5-83e6-f5aaa45d4ffb
-- title:
--   Budget sensitivity of corridor equilibria
-- statement:
--   This result quantifies how much the traffic outcome of a credit market with price floors and ceilings can change when the emission budgets are revised.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and price corridors $[\ell_j,h_j]$. For budgets $B$, a corridor equilibrium is a pair $(\lambda,x)$ with $\ell\le\lambda\le h$, $x\in\mathrm{WE}(\tau+\sum_j\lambda_jg_j)$, $G_j(x)\ge B_j$ whenever $\lambda_j>\ell_j$, and $G_j(x)\le B_j$ whenever $\lambda_j<h_j$.
--
--   Let $(\lambda^1,x^1)$ be a corridor equilibrium for budgets $B^1$ and $(\lambda^2,x^2)$ one for budgets $B^2$. Then
--   $$\mu\,\|x^2-x^1\|^2\ \le\ \sum_j(\lambda^1_j-\lambda^2_j)(B^2_j-B^1_j)\ \le\ \sum_j(h_j-\ell_j)\,|B^2_j-B^1_j| .$$
--
--   Consequences:
--
--   1. The corridor-equilibrium flow depends Hölder-continuously, with exponent $1/2$, on the budgets. The constant depends only on $\mu$ and the corridor widths.
--   2. Since the left-hand side is nonnegative, $\sum_j(\lambda^2_j-\lambda^1_j)(B^2_j-B^1_j)\le0$. In aggregate, corridor prices move opposite to the budgets.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1, p. 25 (strong monotonicity and the total externality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Budget sensitivity of corridor equilibria** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25, strong monotonicity and the total
externality; Section 5.3, pp. 33–34, market equilibria of credit markets; Section 1, p. 3, ETS-II).
Let `τ` be `μ`-strongly monotone on the feasible set, `g_j` constant emission factors, and
`[lo_j, hi_j]` price corridors. Let `(λ¹, x¹)` be a corridor equilibrium for budgets `B¹` and
`(λ², x²)` one for budgets `B²`. Then
`μ ‖x² − x¹‖² ≤ Σ_j (λ¹_j − λ²_j)(B²_j − B¹_j) ≤ Σ_j (hi_j − lo_j) |B²_j − B¹_j|`; in particular the
corridor equilibrium flow depends Hölder-continuously (exponent 1/2) on the budgets. -/
theorem section_7_price_corridor_budget_sensitivity (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (lo hi B₁ B₂ : J → ℝ)
    (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (h₁ : ∀ j, lo j ≤ l₁ j ∧ l₁ j ≤ hi j) (h₂ : ∀ j, lo j ≤ l₂ j ∧ l₂ j ≤ hi j)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g) l₂)
    (hup₁ : ∀ j, lo j < l₁ j → B₁ j ≤ Inst.totalExt (Inst.constExt g) j x₁)
    (hdown₁ : ∀ j, l₁ j < hi j → Inst.totalExt (Inst.constExt g) j x₁ ≤ B₁ j)
    (hup₂ : ∀ j, lo j < l₂ j → B₂ j ≤ Inst.totalExt (Inst.constExt g) j x₂)
    (hdown₂ : ∀ j, l₂ j < hi j → Inst.totalExt (Inst.constExt g) j x₂ ≤ B₂ j) :
    μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ j, (l₁ j - l₂ j) * (B₂ j - B₁ j) ∧
      μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ j, (hi j - lo j) * |B₂ j - B₁ j| := by sorry

end CarbonPricingTraffic
