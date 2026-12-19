-- Prove2me | Theorems.hex_c3.hex_ea.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_price_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:06:38.19642+00:00
-- url     : https://prove2.me/theorems/c3eabc52-500c-53b4-99f4-2517901801f6
-- title:
--   Separate step weights with diminishing scale: convergence of the credit prices
-- statement:
--   This result shows that multi-pollutant trial-and-error pricing with a separate step weight for each credit market and a diminishing common step scale converges to market-clearing credit prices.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Fix weights $w_j>0$ and scales $\alpha_k>0$ with $\alpha_k\sum_jw_j\|g_j\|^2\le\mu$ for all $k$, and assume $\sum_k\alpha_k=\infty$. Start from any $\lambda^0\ge0$ and update
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha_kw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   Then there is a price vector $\bar\lambda$ with
--   $$\lambda^k\longrightarrow\bar\lambda\qquad(k\to\infty),$$
--   and $(\bar\lambda,x^*)$ is again a market equilibrium: $\bar\lambda\ge0$, $x^*\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, and $\bar\lambda_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   **Formalization Note.** The step for pollutant $j$ in round $k$ is `α k * w j`. Emissions are `Inst.totalExt (Inst.constExt g) j`. Convergence of prices is in the product topology on $\mathbb R^J$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant projected pricing with steps `α_k w_j` (`w_j > 0`, `α_k Σ_j w_j ‖g_j‖² ≤ μ`, `Σ α_k = ∞`): the prices `λ_k` converge to a market-equilibrium price vector `λ̄` for the flow `x*`. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (hdiv : ¬ Summable α) :
    ∃ lb : J → ℝ, (∀ j, 0 ≤ lb j) ∧ xstar ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lb j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) := by sorry

end CarbonPricingTraffic
