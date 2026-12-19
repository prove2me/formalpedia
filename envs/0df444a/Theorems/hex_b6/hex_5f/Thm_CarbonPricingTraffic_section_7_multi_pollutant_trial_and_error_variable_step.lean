-- Prove2me | Theorems.hex_b6.hex_5f.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_variable_step
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_variable_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:26.724866+00:00
-- url     : https://prove2.me/theorems/b65ff933-515b-5799-91b1-19a3a3bca1ce
-- title:
--   Multi-pollutant trial-and-error pricing with variable step sizes
-- statement:
--   This result extends trial-and-error pricing with several pollutants to step sizes that vary from round to round.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$. Let $(\lambda^*,x^*)$ be a market equilibrium of the credit markets:
--   $$x^*\in\mathrm{WE}(\tau+\textstyle\sum_j\lambda^*_jg_j),\qquad \lambda^*\ge0,\qquad G_j(x^*)\le B_j,\qquad \lambda^*_j\big(B_j-G_j(x^*)\big)=0 .$$
--
--   Start from any $\lambda_0\ge0$ and update every price from its own observed emissions:
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha_k\big(G_j(x(\lambda_k))-B_j\big)\Big),$$
--   with step sizes $\alpha_k>0$ satisfying $\alpha_k\,C\le\mu$, where $C=\sum_j\|g_j\|^2$. Write $x_k=x(\lambda_k)$. Then:
--
--   1. (Fejér step) for every $k$,
--   $$\|\lambda_{k+1}-\lambda^*\|^2\le\|\lambda_k-\lambda^*\|^2-\alpha_k\,\mu\,\|x_k-x^*\|^2 ;$$
--   2. (weighted summability) for every $n$,
--   $$\mu\sum_{k<n}\alpha_k\|x_k-x^*\|^2\le\|\lambda_0-\lambda^*\|^2 ;$$
--   3. (recurrence) if $\sum_k\alpha_k=\infty$, then for every $\varepsilon>0$ and every $n_0$ there is $k\ge n_0$ with $\|x_k-x^*\|^2<\varepsilon$, i.e. $\liminf_k\|x_k-x^*\|=0$.
--
--   So diminishing schedules such as $\alpha_k=\alpha_0/(k+1)$ still drive the flows towards the market-equilibrium flow, with the distance to the equilibrium prices never increasing.
--
--   **Formalization Note** The divergence condition is stated as `¬ Summable α`, which for positive steps is equivalent to $\sum_k\alpha_k=\infty$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Multi-pollutant trial-and-error pricing with variable step sizes** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: several
pollutants and robust pricing rules; Section 5.3, pp. 33–34, market equilibria of credit markets). Let `τ` be
`μ`-strongly monotone on the feasible set, `g_j` constant emission factors of `J` pollutants with
budgets `B_j`, `xs l ∈ WE(τ + Σ_j l_j g_j)` for every `l ≥ 0`, and `(λ*, x*)` a market equilibrium
(`x* ∈ WE(λ*)`, `G_j(x*) ≤ B_j`, complementary slackness). Run the projected update
`λ_{k+1,j} = max(0, λ_{k,j} + α_k (G_j(x(λ_k)) − B_j))` with steps `α_k > 0`, `α_k Σ_j ‖g_j‖² ≤ μ`.
Then `‖λ_{k+1} − λ*‖² ≤ ‖λ_k − λ*‖² − α_k μ ‖x_k − x*‖²`, so
`μ Σ_{k<n} α_k ‖x_k − x*‖² ≤ ‖λ_0 − λ*‖²`, and if `Σ α_k = ∞` then
`‖x_k − x*‖²` gets arbitrarily small infinitely often (`liminf = 0`). -/
theorem section_7_multi_pollutant_trial_and_error_variable_step (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 ≤ ∑ j, (lam k j - ls j) ^ 2 -
      α k * μ * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (∀ n, μ * ∑ k ∈ Finset.range n, α k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
      ∑ j, (lam 0 j - ls j) ^ 2) ∧
    (¬ Summable α → ∀ ε > 0, ∀ n₀ : ℕ, ∃ k ≥ n₀, ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 < ε) := by sorry

end CarbonPricingTraffic
