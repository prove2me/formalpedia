-- Prove2me | Theorems.hex_c7.hex_63.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_horizon_step_primal_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_horizon_step_primal_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:23:21.378248+00:00
-- url     : https://prove2.me/theorems/c7633881-814e-5913-99f0-29fbaab0d16a
-- title:
--   Horizon-tuned step $c/\sqrt n$: $O(1/\sqrt n)$ potential gap and budget violation of the average flow
-- statement:
--   This result gives explicit $O(1/\sqrt n)$ guarantees for multi-pollutant trial-and-error pricing when the step size is tuned to a known horizon $n$. After $n$ rounds with step $c/\sqrt n$, the average flow is $O(1/\sqrt n)$-optimal in the regulator's potential and violates every emission budget by $O(1/\sqrt n)$.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), and let $\Phi$ be a convex potential of $\tau$. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Assume the squared excess emissions of these flows are bounded, $\sum_j(G_j(x(\lambda))-B_j)^2\le M$ for all $\lambda\ge0$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Fix a horizon $n\ge1$ and a constant $c>0$ with $cC\le\mu\sqrt n$. Run the projected update with step $\alpha=c/\sqrt n$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\Bigl\{0,\ \lambda^k_j+\frac{c}{\sqrt n}\bigl(G_j(x(\lambda^k))-B_j\bigr)\Bigr\},$$
--   and let $\bar x^n=\frac1n\sum_{k=0}^{n-1}x(\lambda^k)$ be the average of the first $n$ equilibrium flows. Then:
--
--   1. $\bar x^n$ is feasible;
--   2. the potential gap satisfies
--   $$\Phi(\bar x^n)-\Phi(x^*)\ \le\ \frac{\|\lambda^0\|^2/c+cM}{2\sqrt n};$$
--   3. for every pollutant $j$,
--   $$G_j(\bar x^n)-B_j\ \le\ \frac{2\,\|\lambda^0-\lambda^*\|}{c\sqrt n}.$$
--
--   So the time-averaged flow approaches the regulator's optimum $\Phi(x^*)$ and the budgets at the same rate $O(1/\sqrt n)$. The choice $c=\|\lambda^0\|/\sqrt M$ balances the two terms of the potential bound. The step condition $cC\le\mu\sqrt n$ holds for all large $n$, and it is needed only for the budget bound. Feasible flows are bounded, so a finite $M$ always exists.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The averaged flow is written coordinatewise as `(∑ k ∈ Finset.range n, xs (lam k) ip) / n`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing with the horizon-tuned step `α = c / √n`, `c C ≤ μ √n`, and squared excess emissions bounded by `M`: the average flow `x̄ⁿ` is feasible, `Φ(x̄ⁿ) − Φ(x*) ≤ (‖λ⁰‖² / c + c M) / (2 √n)` and `G_j(x̄ⁿ) − B_j ≤ 2 ‖λ⁰ − λ*‖ / (c √n)` for every pollutant `j` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_horizon_step_primal_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (M : ℝ) (hM : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 ≤ M)
    (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 0 < c)
    (hcC : c * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ * Real.sqrt n)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt n * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
    xbar ∈ N.feasible ∧
    Φ xbar - Φ xstar ≤ ((∑ j, lam 0 j ^ 2) / c + c * M) / (2 * Real.sqrt n) ∧
    ∀ j, Inst.totalExt (Inst.constExt g) j xbar - B j ≤
      2 * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) / (c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
