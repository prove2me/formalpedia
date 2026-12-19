-- Prove2me | Theorems.hex_d3.hex_4f.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale_price_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:56:54.332021+00:00
-- url     : https://prove2.me/theorems/d34fe3be-197a-5b5a-a5ff-b2c4ea997ebc
-- title:
--   Noisy pricing with weighted steps: convergence of the credit prices
-- statement:
--   This result shows that multi-pollutant trial-and-error pricing with a separate step weight for each credit market still converges to market-clearing credit prices when emissions are measured with errors and the common step scale varies. The weighted errors must be bounded, and their scale-weighted sum must be finite.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   In round $k$ the regulator observes emission levels $o^k\in\mathbb R^J$ instead of the true levels $G(x(\lambda^k))$. Write
--   $$\nu_k=\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}$$
--   for the weighted observation error. Start from $\lambda^0\ge0$, choose scales $\eta_k>0$ with $\eta_kC_w\le\mu$, and update
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\eta_kw_j(o^k_j-B_j)\bigr\}.$$
--   Assume that:
--
--   1. the weighted errors are bounded, $\nu_k\le V$ for all $k$;
--   2. the scale-weighted errors have bounded partial sums, $\sum_{k<n}\eta_k\nu_k\le S$ for all $n$;
--   3. the scales are not summable, $\sum_k\eta_k=\infty$.
--
--   Then there is a price vector $\bar\lambda$ such that
--   $$\lambda^k\longrightarrow\bar\lambda\qquad(k\to\infty),$$
--   and $(\bar\lambda,x^*)$ is again a market equilibrium: $\bar\lambda\ge0$, $x^*\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, and $\bar\lambda_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   So the noisy price process settles at market-clearing prices that implement the same traffic pattern $x^*$; the limit may differ from $\lambda^*$ when market-clearing prices are not unique. With $w\equiv1$ this is the convergence of the credit prices under noisy variable-step pricing. The weights let each credit market adjust at its own speed, for example in proportion to the inverse squared size of its emission factors.
--
--   **Formalization Note.** The scale is the Lean variable `α`, and the step for pollutant $j$ in round $k$ is `α k * w j`. Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. Non-summability is `¬ Summable α`, and convergence of prices is in the product topology on $\mathbb R^J$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing from noisy observations `obs` with steps `α_k w_j`, `α_k ∑_j w_j ‖g_j‖² ≤ μ`, `∑ α_k = ∞`, and weighted errors `ν_k = (∑_j w_j (obs_kj − G_j(x(λᵏ)))²)^{1/2}` with `ν_k ≤ V` and `∑_{k<n} α_k ν_k ≤ S`: the prices `λᵏ` converge to a price vector `λ̄` such that `(λ̄, x*)` is a market equilibrium (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α k * w j * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V)
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S)
    (hdiv : ¬ Summable α) :
    ∃ lb : J → ℝ, (∀ j, 0 ≤ lb j) ∧ xstar ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lb j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) := by sorry

end CarbonPricingTraffic
