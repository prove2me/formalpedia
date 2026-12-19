-- Prove2me | Theorems.hex_9b.hex_f9.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:26:08.758397+00:00
-- url     : https://prove2.me/theorems/9bf9e000-c0b8-5280-b792-3938fedac962
-- title:
--   Multi-pollutant trial-and-error pricing with a separate step size per pollutant
-- statement:
--   This result shows that the decentralized trial-and-error update for several pollutants still converges when every credit market adjusts its price with its own step size.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$. Let $(\lambda^*,x^*)$ be a market equilibrium: $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$, $\lambda^*\ge0$, $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Starting from any $\lambda_0\ge0$, market $j$ updates with its own step size $\alpha_j>0$:
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha_j\big(G_j(x(\lambda_k))-B_j\big)\Big).$$
--   Write $x_k=x(\lambda_k)$ and $C_\alpha=\sum_j\alpha_j\|g_j\|^2$. Then:
--
--   1. (weighted Fejér step) for every $k$,
--   $$\sum_j\frac{(\lambda_{k+1,j}-\lambda^*_j)^2}{\alpha_j}\le\sum_j\frac{(\lambda_{k,j}-\lambda^*_j)^2}{\alpha_j}-(2\mu-C_\alpha)\,\|x_k-x^*\|^2 ;$$
--   2. if $C_\alpha<2\mu$, then $\|x_k-x^*\|^2\to0$.
--
--   The condition $C_\alpha<2\mu$ couples the step sizes only through a weighted sum. A pollutant with small emission factors may therefore use a much larger step than one with large emission factors. The common-step result is the special case $\alpha_j\equiv\alpha$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Multi-pollutant trial-and-error pricing with a separate step size per pollutant**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40: several pollutants and robust pricing rules; Section 5.3, pp. 33–34, market
equilibria of credit markets). Let `τ` be `μ`-strongly monotone on the feasible set, `g_j` constant
emission factors of `J` pollutants with budgets `B_j`, `xs l ∈ WE(τ + Σ_j l_j g_j)` for `l ≥ 0`, and
`(λ*, x*)` a market equilibrium. Each credit market `j` uses its own step `α_j > 0`:
`λ_{k+1,j} = max(0, λ_{k,j} + α_j (G_j(x(λ_k)) − B_j))`. Then in the weighted norm
`Σ_j (λ_j − λ*_j)² / α_j` the distance decreases by at least `(2μ − Σ_j α_j ‖g_j‖²) ‖x_k − x*‖²`
per round, and if `Σ_j α_j ‖g_j‖² < 2μ` then `‖x(λ_k) − x*‖² → 0`. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : J → ℝ) (hα : ∀ j, 0 < α j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 / α j ≤ ∑ j, (lam k j - ls j) ^ 2 / α j -
      (2 * μ - ∑ j, α j * ∑ ip, g j ip ^ 2) * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (∑ j, α j * ∑ ip, g j ip ^ 2 < 2 * μ →
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0)) := by sorry

end CarbonPricingTraffic
