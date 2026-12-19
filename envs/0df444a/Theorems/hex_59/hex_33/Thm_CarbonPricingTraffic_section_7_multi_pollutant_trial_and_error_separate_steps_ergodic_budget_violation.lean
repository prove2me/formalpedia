-- Prove2me | Theorems.hex_59.hex_33.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_ergodic_budget_violation
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_ergodic_budget_violation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:40:20.728405+00:00
-- url     : https://prove2.me/theorems/5933e7a6-7b22-59c6-b35c-d69c9c5a624b
-- title:
--   Weighted multi-pollutant pricing: averaged flow violates budgets by $O(1/n)$
-- statement:
--   This result shows that the time-averaged flow of multi-pollutant trial-and-error pricing with pollutant-specific step sizes is feasible and violates each emission budget by at most $O(1/n)$. No strong response condition is needed.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_{w^{-1}}^2=\sum_jv_j^2/w_j$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Run the projected update with a constant step $\alpha>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\},$$
--   and let $\bar x^n=\frac1n\sum_{k=0}^{n-1}x(\lambda^k)$ be the average of the first $n$ equilibrium flows. If $\alpha C_w\le\mu$, then for every $n\ge1$ the averaged flow $\bar x^n$ is feasible, and for every pollutant $j$,
--   $$n\,\alpha\,w_j\,\bigl(G_j(\bar x^n)-B_j\bigr)\ \le\ 2\sqrt{w_j}\,\|\lambda^0-\lambda^*\|_{w^{-1}},\qquad\text{that is,}\qquad G_j(\bar x^n)\le B_j+\frac{2\|\lambda^0-\lambda^*\|_{w^{-1}}}{\alpha\sqrt{w_j}\,n}.$$
--
--   The individual flows $x(\lambda^k)$ may overshoot a budget in any round. The time average, which measures the emissions over the whole adjustment period, approaches the budgets at rate $O(1/n)$. A larger weight $w_j$ tightens the guarantee for pollutant $j$ by the factor $1/\sqrt{w_j}$.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The averaged flow is written coordinatewise as `(∑ k ∈ Finset.range n, xs (lam k) ip) / n`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Ergodic budget violation of trial-and-error pricing with pollutant-specific steps `α w_j`: for `α C_w ≤ μ` with `C_w = ∑_j w_j ‖g_j‖²` and `n ≥ 1`, the averaged flow `x̄ⁿ = (1/n) ∑_{k<n} x(λᵏ)` is feasible and `n α w_j (G_j(x̄ⁿ) − B_j) ≤ 2 √(w_j ∑_i (λ⁰_i − λ*_i)² / w_i)` for every pollutant `j` (Griesbach et al., arXiv:2508.09280v2: Remark 4.1, p. 25; Section 5.3, pp. 33-34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_ergodic_budget_violation (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
      xbar ∈ N.feasible ∧
      ∀ j, (n : ℝ) * α * w j * (Inst.totalExt (Inst.constExt g) j xbar - B j) ≤
        2 * Real.sqrt (w j * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by sorry

end CarbonPricingTraffic
