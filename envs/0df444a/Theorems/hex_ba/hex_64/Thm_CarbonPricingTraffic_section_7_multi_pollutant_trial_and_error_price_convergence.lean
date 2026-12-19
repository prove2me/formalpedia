-- Prove2me | Theorems.hex_ba.hex_64.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_price_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:57:17.285413+00:00
-- url     : https://prove2.me/theorems/ba64e63e-cd08-5839-ad9f-5c4c3f4cb5ec
-- title:
--   Trial-and-error credit prices converge to a market equilibrium
-- statement:
--   This result shows that decentralized trial-and-error adjustment of credit prices converges, for several pollutants simultaneously, to a market equilibrium price vector.
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). For each pollutant $j\in J$ let $g_j\in\mathbb R^P$ be constant emission factors with total emissions $G_j(x)=\sum_pg_{j,p}x_p$, and let $B\in\mathbb R^J$ be a feasible budget vector (some feasible flow respects it). For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$. Starting from any $\lambda_0\ge0$, update each price by its own excess emissions,
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha\big(G_j(x(\lambda_k))-B_j\big)\Big),\qquad\alpha\sum_j\|g_j\|^2<2\mu.$$
--   Then there are a price vector $\bar\lambda\ge0$ and a flow $\bar x\in\mathrm{WE}(\bar\lambda)$ such that:
--
--   1. $(\bar x,\bar\lambda)$ is a market equilibrium of the credit schemes (Section 5.3): $G_j(\bar x)\le B_j$ and $\bar\lambda_j\,(G_j(\bar x)-B_j)=0$ for all $j$;
--   2. the prices converge: $\lambda_k\to\bar\lambda$;
--   3. the realized flows converge: $\|x(\lambda_k)-\bar x\|^2\to0$.
--
--   With several pollutants there is in general no least implementing price vector, and the market equilibrium price vectors may form a whole set. The simple rule nevertheless settles on one of them, using only observed emissions.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes); Definition 2.2, p. 9; Section 7 (Conclusion), p. 40 (robust pricing rules)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error credit prices converge to a market equilibrium price vector** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3,
pp. 33–34: `(x, λ)` is a market equilibrium of the tradable credit schemes if `x ∈ WE(λ)`,
`G_j(x) ≤ B_j` and `λ_j (G_j(x) − B_j) = 0`; Definition 2.2, p. 9; Section 7, p. 40, robust pricing
rules). Let `τ` be continuous and `μ`-strongly monotone on the feasible set (`μ > 0`), `g_j`
constant factors of pollutants `j ∈ J`, `B` a budget vector respected by some feasible flow, and
`xs l ∈ WE(τ + ∑_j l_j g_j)` for `l ≥ 0`. Run the per-pollutant update
`λ_{k+1,j} = max(0, λ_{k,j} + α (G_j(x(λ_k)) − B_j))` from any `λ₀ ≥ 0`, with
`α ∑_j ‖g_j‖² < 2μ`. Then the price vectors converge, `λ_k → λ̄`, to a market equilibrium price
vector: there is `x̄ ∈ WE(λ̄)` respecting `B` with `λ̄_j (G_j(x̄) − B_j) = 0` for all `j`, and the
realized flows converge to `x̄`. -/
theorem section_7_multi_pollutant_trial_and_error_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
