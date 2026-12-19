-- Prove2me | Theorems.hex_cb.hex_e7.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_step_error_bound
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_step_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:29:51.290478+00:00
-- url     : https://prove2.me/theorems/cbe7cd79-24f7-5ecd-9be1-2c57b94b528a
-- title:
--   Noisy trial-and-error pricing with a variable step schedule: ‖λ_{k+1} − λ*‖_w ≤ √(1 − η_k κ) ‖λ_k − λ*‖_w + η_k e_k
-- statement:
--   **Noisy trial-and-error pricing with a variable step-size schedule: one-step bound and an explicit error bound.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator observes emissions with an error and uses a step-size schedule $(\eta_k)$. In period $k$ it observes $o_{k,j}$ instead of $G_j(x(\lambda^k))$, and starting from $\lambda^0\ge0$ it sets
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\eta_kw_j\bigl(o_{k,j}-B_j\bigr)\bigr\}.$$
--   The size of the period-$k$ error is measured in the dual weighted norm,
--   $$e_k=\Bigl(\sum_jw_j\bigl(o_{k,j}-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}.$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. for every $k$: $\eta_k>0$, $\eta_k\kappa\le1$ and $\eta_kC_w^2\le\kappa\mu^2$.
--
--   Let $q_k=\sqrt{1-\eta_k\kappa}$. Then:
--
--   1. (one-step bound) for every $k$, $\|\lambda^{k+1}-\lambda^*\|_w\le q_k\,\|\lambda^k-\lambda^*\|_w+\eta_ke_k$;
--   2. (error bound) for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w\le\Bigl(\prod_{k=0}^{n-1}q_k\Bigr)\|\lambda^0-\lambda^*\|_w+\sum_{i=0}^{n-1}\Bigl(\prod_{k=i+1}^{n-1}q_k\Bigr)\eta_ie_i .$$
--
--   With constant steps and a uniform error bound this is the noisy weighted linear rate. The bound separates the contraction earned by the steps from the error injected at each step, weighted by the step size and discounted by the later contractions.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Here $C_w$ is written out as `∑ j, w j * ∑ ip, g j ip ^ 2`; the inner product $\prod_{k=i+1}^{n-1}$ is over `Finset.Ico (i + 1) n` and equals $1$ for $i=n-1$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Weighted multi-pollutant trial-and-error pricing with observed emissions o_k and period-dependent steps η_k w_j (η_k > 0, η_k κ ≤ 1, η_k C_w² ≤ κ μ²), with q_k = √(1 − η_k κ) and e_k = √(Σ_j w_j (o_kj − G_j(x(λ_k)))²): ‖λ_{k+1} − λ*‖_w ≤ q_k ‖λ_k − λ*‖_w + η_k e_k, and ‖λ_n − λ*‖_w ≤ (∏_{k<n} q_k) ‖λ_0 − λ*‖_w + Σ_{i<n} (∏_{i<k<n} q_k) η_i e_i. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_step_error_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + η k * w j * (obs k j - B j))) :
    (∀ k, Real.sqrt (∑ j, (lam (k + 1) j - ls j) ^ 2 / w j) ≤
        Real.sqrt (1 - η k * κ) * Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) + η k * Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) ∧
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      (∏ k ∈ Finset.range n, Real.sqrt (1 - η k * κ)) * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        ∑ i ∈ Finset.range n, (∏ k ∈ Finset.Ico (i + 1) n, Real.sqrt (1 - η k * κ)) * (η i * Real.sqrt (∑ j, w j * (obs i j - Inst.totalExt (Inst.constExt g) j (xs (lam i))) ^ 2)) := by sorry

end CarbonPricingTraffic
