-- Prove2me | Theorems.hex_b3.hex_22.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_variable_step_flow_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_variable_step_flow_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:40:07.756074+00:00
-- url     : https://prove2.me/theorems/b32232f9-df9d-5325-9631-62a12b0839b3
-- title:
--   Noisy variable-step pricing: convergence of the equilibrium flows
-- statement:
--   This result shows that multi-pollutant trial-and-error pricing still drives traffic to the market-equilibrium flow when emissions are measured with errors and the step sizes vary. The errors must be bounded, and their step-weighted sum must be finite.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   In round $k$ the regulator observes emission levels $o^k\in\mathbb R^J$ instead of the true levels $G(x(\lambda^k))$. Write $\nu_k=\|o^k-G(x(\lambda^k))\|$. Start from $\lambda^0\ge0$, choose steps $\alpha_k>0$ with $\alpha_kC\le\mu$, and update
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha_k(o^k_j-B_j)\bigr\}.$$
--   Assume that:
--
--   1. the errors are bounded, $\nu_k\le V$ for all $k$;
--   2. the step-weighted errors have bounded partial sums, $\sum_{k<n}\alpha_k\nu_k\le S$ for all $n$;
--   3. the steps are not summable, $\sum_k\alpha_k=\infty$.
--
--   Then the equilibrium flows converge to the market-equilibrium flow:
--   $$\|x(\lambda^k)-x^*\|^2\ \longrightarrow\ 0\qquad(k\to\infty).$$
--
--   Typical admissible choices are diminishing steps $\alpha_k\asymp 1/k$ with errors $\nu_k=O(k^{-\delta})$ for some $\delta>0$, or any bounded errors that vanish after finitely many rounds.
--
--   **Formalization Note.** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. Non-summability is `¬ Summable α`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy multi-pollutant projected pricing with variable steps `α_k C ≤ μ`, `Σ α_k = ∞`, bounded errors `ν_k ≤ V` and `Σ_{k<n} α_k ν_k ≤ S`: the flow error `‖x(λ_k) − x*‖²` tends to `0`. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_variable_step_flow_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α k * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V)
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S)
    (hdiv : ¬ Summable α) :
    Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
