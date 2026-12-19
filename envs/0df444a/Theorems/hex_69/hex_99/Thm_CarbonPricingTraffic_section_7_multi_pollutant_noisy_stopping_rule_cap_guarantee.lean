-- Prove2me | Theorems.hex_69.hex_99.Thm_CarbonPricingTraffic_section_7_multi_pollutant_noisy_stopping_rule_cap_guarantee
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_noisy_stopping_rule_cap_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:49:32.07117+00:00
-- url     : https://prove2.me/theorems/6999fb9c-3b29-5cad-8b54-8054050bbc9a
-- title:
--   Noisy multi-pollutant pricing: at the stopping time every cap is nearly met
-- statement:
--   **Noisy multi-pollutant pricing: when the stopping rule fires, every cap is nearly met.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_pg_{j,p}x_p$ and caps are $B_j$. Write $C=\sum_j\|g_j\|^2$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$: $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Starting from $\lambda^0\ge0$, the regulator observes noisy emissions $o^k$ with $\|o^k-G(x(\lambda^k))\|\le V$ and updates
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha(o^k_j-B_j)\}.$$
--   Assume:
--
--   1. $\kappa>0$ and, for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2$;
--   2. $\alpha>0$, $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and take a threshold $\theta>2\alpha V/(1-q)$. Then:
--
--   1. **(cap guarantee)** whenever $\|\lambda^n-\lambda^{n+1}\|\le\theta$, every pollutant $j$ satisfies
--   $$(1-q)\,\mu\,\bigl(G_j(x(\lambda^n))-B_j\bigr)\le\|g_j\|\sqrt C\,(\theta+\alpha V);$$
--   2. **(termination)** some $n$ satisfies $\|\lambda^n-\lambda^{n+1}\|\le\theta$.
--
--   So even with noisy measurements, stopping on small price updates guarantees that each emission cap is exceeded by at most $\|g_j\|\sqrt C(\theta+\alpha V)/((1-q)\mu)$.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. $\|g_j\|=\sqrt{\sum_pg_{j,p}^2}$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Cap guarantee of the noisy stopping rule: under the hypotheses of the noisy linear rate with `κ > 0`, `q = √(1 − α κ)` and `C = ∑_j ‖g_j‖²`, for every threshold `θ > 2 α V / (1 − q)`, (1) `‖λ_n − λ_{n+1}‖ ≤ θ` implies `(1 − q) μ (G_j(x(λ_n)) − B_j) ≤ ‖g_j‖ √C (θ + α V)` for every `j`, and (2) some `n` satisfies `‖λ_n − λ_{n+1}‖ ≤ θ`. -/
theorem section_7_multi_pollutant_noisy_stopping_rule_cap_guarantee (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
        ∀ j, (1 - Real.sqrt (1 - α * κ)) * (μ * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j)) ≤
          Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, ∑ ip, g j ip ^ 2) * (θ + α * V)) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ θ) := by sorry

end CarbonPricingTraffic
