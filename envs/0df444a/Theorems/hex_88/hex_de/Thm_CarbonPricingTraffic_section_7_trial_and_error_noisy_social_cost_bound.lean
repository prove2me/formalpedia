-- Prove2me | Theorems.hex_88.hex_de.Thm_CarbonPricingTraffic_section_7_trial_and_error_noisy_social_cost_bound
-- name    : CarbonPricingTraffic.section_7_trial_and_error_noisy_social_cost_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:20:06.88106+00:00
-- url     : https://prove2.me/theorems/88dec033-435d-5cbf-8480-dca2427b347e
-- title:
--   Social-cost bound for weighted trial-and-error pricing with noisy emission measurements
-- statement:
--   **Carbon-inclusive social cost under weighted trial-and-error pricing with noisy emission measurements.**
--
--   Consider a traffic network whose latency map $\tau$ is, on the feasible flows, $\mu$-strongly monotone ($\mu>0$) and $L_\tau$-Lipschitz ($L_\tau\ge0$), with $J$ pollutants with constant emission factors $g_j$, totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$, caps $B_j$ and arbitrary social costs $\sigma_j\in\mathbb R$. Let $x(\lambda)$ be a Wardrop equilibrium at nonnegative prices $\lambda$, and let $(\lambda^*,x^*)$ be an equilibrium price satisfying the caps with complementary slackness. Fix weights $w_j>0$, a step size $\alpha>0$ and $\kappa$ such that:
--
--   1. the emission response is $\kappa$-strong in the weighted norm, i.e. $\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\sum_j(\lambda_j-\lambda^*_j)^2/w_j$ for all $\lambda\ge0$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$, where $C_w=\sum_jw_j\|g_j\|^2$.
--
--   The regulator observes emissions $o^k_j$ instead of $G_j(x(\lambda^k))$ and updates
--   $$\lambda^{k+1}_j=\max\bigl\{0,\;\lambda^k_j+\alpha w_j\bigl(o^k_j-B_j\bigr)\bigr\}$$
--   from $\lambda^0\ge0$. The measurement error is bounded in the weighted norm:
--   $$\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}\le V\quad\text{for all }k.$$
--
--   Write $r=\sqrt{1-\alpha\kappa}$, $s_0=\bigl(\sum_j(\lambda^0_j-\lambda^*_j)^2/w_j\bigr)^{1/2}$, $K=\sqrt{C_w}/\mu$ and
--   $$E_n=r^ns_0+\alpha V\sum_{i=0}^{n-1}r^i .$$
--   Then for every $n$ the carbon-inclusive social cost $S(x)=\langle\tau(x),x\rangle+\sum_j\sigma_jG_j(x)$ satisfies
--   $$\bigl|S(x(\lambda^n))-S(x^*)\bigr|\le\Bigl(L_\tau\|x^*\|+\|\tau(x^*)\|+\sum_j|\sigma_j|\,\|g_j\|\Bigr)K\,E_n+L_\tau K^2E_n^2 .$$
--
--   The social cost therefore eventually stays within a neighbourhood of its equilibrium value whose size is proportional to the measurement error. With exact measurements ($V=0$) the bound reduces to the noiseless social-cost rate.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`, and the hypotheses are those of the weighted noisy multi-pollutant linear-rate theorem plus Lipschitz continuity of $\tau$ on the feasible flows.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted noisy multi-pollutant linear-rate theorem and L_τ-Lipschitz τ, with r = √(1 − α κ), E_n = rⁿ s_0 + α V Σ_{i<n} rⁱ and K = √C_w / μ: the social cost S(x) = ⟨τ(x),x⟩ + Σ_j σ_j G_j(x) satisfies |S(x(λⁿ)) − S(x*)| ≤ (L_τ ‖x*‖ + ‖τ(x*)‖ + Σ_j |σ_j| ‖g_j‖) K E_n + L_τ K² E_n². -/
theorem section_7_trial_and_error_noisy_social_cost_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 ≤ Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) (σ : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ n, |(∑ ip, τ (xs (lam n)) ip * xs (lam n) ip +
          ∑ j, σ j * Inst.totalExt (Inst.constExt g) j (xs (lam n))) -
        (∑ ip, τ xstar ip * xstar ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g) j xstar)| ≤
      (Lτ * Real.sqrt (∑ ip, xstar ip ^ 2) + Real.sqrt (∑ ip, τ xstar ip ^ 2) +
          ∑ j, |σ j| * Real.sqrt (∑ ip, g j ip ^ 2)) *
          (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) *
          (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
            α * V * ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ) ^ i) +
        Lτ * (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) ^ 2 *
          (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
            α * V * ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ) ^ i) ^ 2 := by sorry

end CarbonPricingTraffic
