-- Prove2me | Theorems.hex_83.hex_c3.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_iteration_complexity
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_iteration_complexity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:48:48.06291+00:00
-- url     : https://prove2.me/theorems/83c312f7-a691-5e93-8eb8-bf8ad88161b6
-- title:
--   Multi-pollutant trial-and-error pricing: exponential decay and iteration count
-- statement:
--   **Multi-pollutant trial-and-error pricing: exponential decay and an explicit iteration count.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Write $C=\sum_j\|g_j\|^2$.
--
--   Starting from $\lambda^0\ge0$, run the projected trial-and-error update
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha(G_j(x(\lambda^k))-B_j)\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$.
--
--   Let $D_n=\|\lambda^n-\lambda^*\|^2$. Then:
--
--   1. for every $n$,
--   $$D_n\le e^{-\alpha\kappa n}\,D_0;$$
--   2. for every accuracy $\varepsilon>0$ and every $n$ with
--   $$\alpha\kappa\,n\ge\log\frac{D_0}{\varepsilon},$$
--   we have $D_n\le\varepsilon$.
--
--   Thus $O\bigl(\tfrac1{\alpha\kappa}\log\tfrac{D_0}{\varepsilon}\bigr)$ rounds of price adjustment suffice to reach squared accuracy $\varepsilon$. This turns the linear rate of the Section 7 multi-pollutant scheme into an explicit iteration count.
--
--   **Formalization Note** Lean's `Real.log` is $0$ at $0$, so when $D_0=0$ the condition in part 2 reads $0\le\alpha\kappa n$. Part 2 holds in that case too, because then $D_n=0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Iteration complexity of multi-pollutant trial-and-error pricing: under the hypotheses of the linear rate, `‖λ_n − λ*‖² ≤ exp(−α κ n) ‖λ_0 − λ*‖²`, and `‖λ_n − λ*‖² ≤ ε` as soon as `α κ n ≥ log(‖λ_0 − λ*‖² / ε)`. -/
theorem section_7_multi_pollutant_trial_and_error_iteration_complexity (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    (∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤ Real.exp (-(α * κ * n)) * ∑ j, (lam 0 j - ls j) ^ 2) ∧
    (∀ ε > 0, ∀ n : ℕ, Real.log ((∑ j, (lam 0 j - ls j) ^ 2) / ε) ≤ α * κ * n →
      ∑ j, (lam n j - ls j) ^ 2 ≤ ε) := by sorry

end CarbonPricingTraffic
