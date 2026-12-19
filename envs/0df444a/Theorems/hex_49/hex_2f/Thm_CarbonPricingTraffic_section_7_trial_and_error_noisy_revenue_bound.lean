-- Prove2me | Theorems.hex_49.hex_2f.Thm_CarbonPricingTraffic_section_7_trial_and_error_noisy_revenue_bound
-- name    : CarbonPricingTraffic.section_7_trial_and_error_noisy_revenue_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:44:01.775855+00:00
-- url     : https://prove2.me/theorems/492f3133-977b-58a9-980b-482df6d15612
-- title:
--   Revenue bound for weighted trial-and-error pricing with noisy emission measurements
-- statement:
--   **Revenue under weighted trial-and-error pricing with noisy emission measurements.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ on the feasible flows ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$, totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$ and caps $B_j$. Let $x(\lambda)$ be a Wardrop equilibrium at nonnegative prices $\lambda$, and let $(\lambda^*,x^*)$ be an equilibrium price satisfying the caps with complementary slackness. Fix weights $w_j>0$, a step size $\alpha>0$ and $\kappa$ such that:
--
--   1. the emission response is $\kappa$-strong in the weighted norm, i.e. $\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\sum_j(\lambda_j-\lambda^*_j)^2/w_j$ for all $\lambda\ge0$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$, where $C_w=\sum_jw_j\|g_j\|^2$.
--
--   The regulator observes emissions $o^k_j$ instead of $G_j(x(\lambda^k))$ and updates
--   $$\lambda^{k+1}_j=\max\bigl\{0,\;\lambda^k_j+\alpha w_j\bigl(o^k_j-B_j\bigr)\bigr\}$$
--   from $\lambda^0\ge0$. The measurement error is bounded in the weighted norm:
--   $$\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}\le V\quad\text{for all }k.$$
--
--   Write $r=\sqrt{1-\alpha\kappa}$, $s_0=\bigl(\sum_j(\lambda^0_j-\lambda^*_j)^2/w_j\bigr)^{1/2}$, $L_j=\|g_j\|\sqrt{C_w}/\mu$ and
--   $$E_n=r^ns_0+\alpha V\sum_{i=0}^{n-1}r^i .$$
--   Then for every $n$ the revenue $R_n=\sum_j\lambda^n_jG_j(x(\lambda^n))$ satisfies
--   $$|R_n-R^*|\le\Bigl(\sum_j\sqrt{w_j}\,|G_j(x^*)|+|\lambda^*_j|L_j\Bigr)E_n+\Bigl(\sum_j\sqrt{w_j}\,L_j\Bigr)E_n^2,$$
--   where $R^*=\sum_j\lambda^*_jG_j(x^*)$, which equals $\sum_j\lambda^*_jB_j$ by complementary slackness.
--
--   Since $E_n\to\alpha V/(1-r)$ when $\alpha\kappa>0$, the revenue eventually lies within a neighbourhood of $R^*$ whose size is proportional to the measurement error. With exact measurements ($V=0$), the bound reduces to the noiseless revenue rate.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`, and the hypotheses are exactly those of the weighted noisy multi-pollutant linear-rate theorem.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted noisy multi-pollutant linear-rate theorem, with r = √(1 − α κ), s_0 = ‖λ⁰ − λ*‖_w and E_n = rⁿ s_0 + α V Σ_{i<n} rⁱ, the revenue R_n = Σ_j λⁿ_j G_j(x(λⁿ)) satisfies |R_n − R*| ≤ A E_n + C E_n² with A = Σ_j (√w_j |G_j(x*)| + |λ*_j| L_j), C = Σ_j √w_j L_j, L_j = ‖g_j‖ √C_w / μ. -/
theorem section_7_trial_and_error_noisy_revenue_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ n, |∑ j, lam n j * Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
        ∑ j, ls j * Inst.totalExt (Inst.constExt g) j xstar| ≤
      (∑ j, (Real.sqrt (w j) * |Inst.totalExt (Inst.constExt g) j xstar| +
          |ls j| * (Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ))) *
          (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
            α * V * ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ) ^ i) +
        (∑ j, Real.sqrt (w j) *
          (Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ)) *
          (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
            α * V * ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ) ^ i) ^ 2 := by sorry

end CarbonPricingTraffic
