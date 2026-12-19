-- Prove2me | Theorems.hex_91.hex_62.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_variable_step_ergodic
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_variable_step_ergodic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:59:12.411372+00:00
-- url     : https://prove2.me/theorems/91624097-7227-54ae-9468-914279797676
-- title:
--   Noisy variable-step pricing: rate for the step-weighted average flow
-- statement:
--   This result gives an explicit rate for the step-weighted average flow of multi-pollutant trial-and-error pricing when emissions are measured with errors and the step sizes vary.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   In round $k$ the regulator observes $o^k\in\mathbb R^J$ instead of $G(x(\lambda^k))$. Write $\nu_k=\|o^k-G(x(\lambda^k))\|$. Start from $\lambda^0\ge0$, choose steps $\alpha_k>0$ with $\alpha_kC\le\mu$, and update
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha_k(o^k_j-B_j)\bigr\}.$$
--   Assume that $\sum_{k<n}\alpha_k\nu_k\le S$ for all $n$. For $n\ge1$ put $A_n=\sum_{k<n}\alpha_k$, and let
--   $$\bar x^n=\frac1{A_n}\sum_{k<n}\alpha_k\,x(\lambda^k)$$
--   be the step-weighted average flow. Then
--   $$A_n\,\mu\,\|\bar x^n-x^*\|^2\ \le\ \bigl(\|\lambda^0-\lambda^*\|+S\bigr)^2+2S^2 .$$
--
--   So $\|\bar x^n-x^*\|^2=O(1/A_n)$, and the average flow converges to $x^*$ whenever $\sum_k\alpha_k=\infty$. The errors $\nu_k$ themselves need not be bounded. Without errors ($S=0$) the bound reduces to the noiseless estimate $\|\lambda^0-\lambda^*\|^2$.
--
--   **Formalization Note.** The weighted average is taken coordinatewise. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy multi-pollutant projected pricing with variable steps `α_k C ≤ μ` and `Σ_{k<n} α_k ν_k ≤ S`: the step-weighted average flow `x̄ₙ` satisfies `Aₙ μ ‖x̄ₙ − x*‖² ≤ (‖λ₀ − λ*‖ + S)² + 2S²`, `Aₙ = Σ_{k<n} α_k`. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_variable_step_ergodic (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S)
    (n : ℕ) (hn : 0 < n) :
    let A := ∑ k ∈ Finset.range n, α k
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A
    A * μ * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤
      (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2 := by sorry

end CarbonPricingTraffic
