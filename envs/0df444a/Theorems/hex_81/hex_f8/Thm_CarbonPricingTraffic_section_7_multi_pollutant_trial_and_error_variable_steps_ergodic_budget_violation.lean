-- Prove2me | Theorems.hex_81.hex_f8.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_variable_steps_ergodic_budget_violation
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_variable_steps_ergodic_budget_violation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:07:38.259082+00:00
-- url     : https://prove2.me/theorems/81f855e6-cf76-503b-a84b-15d4842e4b72
-- title:
--   Variable steps: ergodic budget violation $O(1/A_n)$ of the weighted average flow
-- statement:
--   This result is the variable-step version of the ergodic budget bound for multi-pollutant trial-and-error pricing. The step-weighted average flow is feasible, and it violates each emission budget by at most $O(1/A_n)$, where $A_n$ is the sum of the steps used so far. No strong response condition is needed.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Run the projected update with steps $\alpha_k>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha_k\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   Let $A_n=\sum_{k=0}^{n-1}\alpha_k$, and let
--   $$\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$$
--   be the step-weighted average of the first $n$ equilibrium flows. If $\alpha_kC\le\mu$ for every $k$, then for every $n\ge1$ the averaged flow $\bar x^n$ is feasible, and for every pollutant $j$,
--   $$A_n\bigl(G_j(\bar x^n)-B_j\bigr)\ \le\ 2\,\|\lambda^0-\lambda^*\|,\qquad\text{that is,}\qquad G_j(\bar x^n)\le B_j+\frac{2\|\lambda^0-\lambda^*\|}{A_n}.$$
--
--   The bound depends on the steps only through their sum. Whenever $\sum_k\alpha_k=\infty$, for example with diminishing steps $\alpha_k=c/\sqrt{k+1}$, the averaged flow meets every budget in the limit, and the steps need not be tuned to a time horizon. With a constant step $\alpha$ the bound reduces to the constant-step ergodic budget bound, since then $A_n=n\alpha$.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The averaged flow is written coordinatewise as `(∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing with variable steps `α_k`, `α_k C ≤ μ`: the step-weighted average flow `x̄ⁿ = A_n⁻¹ ∑_{k<n} α_k x(λᵏ)` is feasible and `A_n (G_j(x̄ⁿ) − B_j) ≤ 2 ‖λ⁰ − λ*‖` for every pollutant `j`, where `A_n = ∑_{k<n} α_k` (Griesbach et al., arXiv:2508.09280v2: Section 7, p. 40; Section 5.3, pp. 33–34). -/
theorem section_7_multi_pollutant_trial_and_error_variable_steps_ergodic_budget_violation (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, α k
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A
      xbar ∈ N.feasible ∧
      ∀ j, A * (Inst.totalExt (Inst.constExt g) j xbar - B j) ≤
        2 * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) := by sorry

end CarbonPricingTraffic
