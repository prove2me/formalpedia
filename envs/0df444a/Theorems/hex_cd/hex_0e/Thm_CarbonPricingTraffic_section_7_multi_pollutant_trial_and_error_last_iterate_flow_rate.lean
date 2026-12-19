-- Prove2me | Theorems.hex_cd.hex_0e.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_last_iterate_flow_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_last_iterate_flow_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:15:04.092247+00:00
-- url     : https://prove2.me/theorems/cd0e03af-fca6-5dad-bf37-70a88937ac4c
-- title:
--   Multi-pollutant pricing: last-iterate flow convergence rate
-- statement:
--   This result gives a last-iterate convergence rate for the equilibrium flows under multi-pollutant trial-and-error pricing. No strong response condition is needed.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Run the projected update with a constant step $\alpha>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   If $\alpha C\le\mu$, then for every $n\ge0$,
--   $$(n+1)\,\Bigl(\alpha\mu\,\|x(\lambda^n)-x^*\|^2\Bigr)^2\ \le\ 24\,\|\lambda^0-\lambda^*\|^4 .$$
--
--   Equivalently, $\|x(\lambda^n)-x^*\|^2\le\sqrt{24}\,\|\lambda^0-\lambda^*\|^2/(\alpha\mu\sqrt{n+1})$. The flows of the current round therefore converge to the equilibrium flow at rate $O(n^{-1/4})$ in norm. This holds for the last round itself, not only on average, and without the response modulus $\kappa$ of the linear-rate results.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares; $\|\lambda^0-\lambda^*\|^4$ is the square of $\sum_j(\lambda^0_j-\lambda^*_j)^2$. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For `α C ≤ μ` and a market equilibrium `(λ*, x*)`, the flows of round `n` satisfy `(n + 1) (αμ ‖x(λⁿ) - x*‖²)² ≤ 24 ‖λ⁰ - λ*‖⁴`. -/
theorem section_7_multi_pollutant_trial_and_error_last_iterate_flow_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, ((n : ℝ) + 1) * (α * μ * ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ^ 2 ≤
      24 * (∑ j, (lam 0 j - ls j) ^ 2) ^ 2 := by sorry

end CarbonPricingTraffic
