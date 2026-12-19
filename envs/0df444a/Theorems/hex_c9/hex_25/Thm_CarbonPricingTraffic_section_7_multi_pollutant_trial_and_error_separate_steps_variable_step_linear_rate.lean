-- Prove2me | Theorems.hex_c9.hex_25.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_variable_step_linear_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_variable_step_linear_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:23:39.017784+00:00
-- url     : https://prove2.me/theorems/c92544ea-cf79-5cc0-8145-20169dc6a69b
-- title:
--   Trial-and-error pricing with a variable step schedule: ‖λ_n − λ*‖_w² ≤ ∏_{k<n}(1 − η_k κ) ‖λ_0 − λ*‖_w²
-- statement:
--   **Trial-and-error pricing with a variable step-size schedule: the squared weighted distance to the equilibrium contracts by the factor $1-\eta_k\kappa$ in period $k$.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator uses a step-size schedule $(\eta_k)$ that may change from period to period. Starting from $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\eta_kw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. for every $k$: $\eta_k>0$, $\eta_k\kappa\le1$ and $\eta_kC_w^2\le\kappa\mu^2$.
--
--   Then for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w^2\ \le\ \prod_{k=0}^{n-1}(1-\eta_k\kappa)\,\|\lambda^0-\lambda^*\|_w^2\ \le\ \exp\Bigl(-\kappa\sum_{k=0}^{n-1}\eta_k\Bigr)\|\lambda^0-\lambda^*\|_w^2 .$$
--
--   With a constant schedule this is the weighted linear rate $(1-\alpha\kappa)^n$. The bound shows that the progress of the scheme is governed by the cumulative step $\sum_{k<n}\eta_k$, so a regulator may start with large steps and reduce them later, or the reverse, while keeping an explicit guarantee.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Here $C_w$ is written out as `∑ j, w j * ∑ ip, g j ip ^ 2`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Weighted multi-pollutant trial-and-error pricing with period-dependent steps η_k w_j, where η_k > 0, η_k κ ≤ 1 and η_k C_w² ≤ κ μ² for every k: ‖λ_n − λ*‖_w² ≤ ∏_{k<n}(1 − η_k κ) ‖λ_0 − λ*‖_w² ≤ exp(−κ Σ_{k<n} η_k) ‖λ_0 − λ*‖_w². -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_variable_step_linear_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηκ : ∀ k, η k * κ ≤ 1)
    (hηC : ∀ k, η k * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤
        (∏ k ∈ Finset.range n, (1 - η k * κ)) * ∑ j, (lam 0 j - ls j) ^ 2 / w j ∧
      (∏ k ∈ Finset.range n, (1 - η k * κ)) * ∑ j, (lam 0 j - ls j) ^ 2 / w j ≤
        Real.exp (-(κ * ∑ k ∈ Finset.range n, η k)) * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by sorry

end CarbonPricingTraffic
