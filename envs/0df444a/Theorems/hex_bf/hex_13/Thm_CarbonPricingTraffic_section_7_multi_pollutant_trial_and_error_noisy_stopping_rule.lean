-- Prove2me | Theorems.hex_bf.hex_13.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_stopping_rule
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_stopping_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:33:07.462781+00:00
-- url     : https://prove2.me/theorems/bf133f0c-fba4-5270-acfb-6fd0a4b923ca
-- title:
--   Noisy multi-pollutant pricing: a correct and terminating stopping rule
-- statement:
--   **Noisy multi-pollutant pricing: a correct and terminating stopping rule.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Write $C=\sum_j\|g_j\|^2$.
--
--   Starting from $\lambda^0\ge0$, the regulator observes noisy emissions $o^k$ and updates
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha(o^k_j-B_j)\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ with $\kappa>0$: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$;
--   3. $\|o^k-G(x(\lambda^k))\|\le V$ for all $k$.
--
--   Let $q=\sqrt{1-\alpha\kappa}\in[0,1)$ and pick a threshold $\theta>2\alpha V/(1-q)$. Consider the rule "stop at the first $n$ with $\|\lambda^n-\lambda^{n+1}\|\le\theta$". Then:
--
--   1. **(correctness)** whenever $\|\lambda^n-\lambda^{n+1}\|\le\theta$, we have
--   $$(1-q)\,\|\lambda^n-\lambda^*\|\le\theta+\alpha V;$$
--   2. **(termination)** some $n$ satisfies $\|\lambda^n-\lambda^{n+1}\|\le\theta$.
--
--   So even with noisy emission data, monitoring the size of the price updates gives a stopping rule that terminates. When it stops, the price is within $(\theta+\alpha V)/(1-q)$ of the equilibrium price. The lower limit $2\alpha V/(1-q)$ on the threshold reflects that the updates need not become smaller than the noise permits.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Stopping rule for noisy multi-pollutant pricing: under the hypotheses of the noisy linear rate with `κ > 0` and `q = √(1 − α κ)`, for every threshold `θ > 2 α V / (1 − q)`, (1) `‖λ_n − λ_{n+1}‖ ≤ θ` implies `(1 − q) ‖λ_n − λ*‖ ≤ θ + α V`, and (2) some `n` satisfies `‖λ_n − λ_{n+1}‖ ≤ θ`. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_stopping_rule (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ θ > 2 * α * V / (1 - Real.sqrt (1 - α * κ)),
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ θ →
        (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ θ + α * V) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ θ) := by sorry

end CarbonPricingTraffic
