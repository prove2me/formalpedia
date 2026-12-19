-- Prove2me | Theorems.hex_4f.hex_04.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_cumulative_flow_error
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_cumulative_flow_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:50:31.491291+00:00
-- url     : https://prove2.me/theorems/4f0452c9-169d-59e1-8916-1567ac0a3a1a
-- title:
--   Cumulative flow error of noisy multi-pollutant pricing: μ(1 − q) Σ ‖x(λ_n) − x*‖ ≤ √C_w (‖λ_0 − λ*‖_w + α Σ e_k)
-- statement:
--   **Cumulative flow error of noisy multi-pollutant pricing: the total deviation of the traffic flows from the equilibrium flow is bounded by the initial price error plus the total measurement error.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   Starting from $\lambda^0\ge0$, the regulator observes noisy emissions $o^k$ and updates
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha w_j(o^k_j-B_j)\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and let
--   $$e_k=\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}$$
--   be the weighted observation error in period $k$. Then:
--
--   1. (cumulative flow bound) for every $N$,
--   $$\mu\,(1-q)\sum_{n=0}^{N-1}\|x(\lambda^n)-x^*\|\le\sqrt{C_w}\,\Bigl(\|\lambda^0-\lambda^*\|_w+\alpha\sum_{k=0}^{N-1}e_k\Bigr),$$
--   where $\|\cdot\|$ is the Euclidean norm on path flows;
--   2. (summability) if $\kappa>0$ and $\sum_ke_k<\infty$, then $\sum_n\|x(\lambda^n)-x^*\|<\infty$.
--
--   The flows are what road users experience. The bound says that the total deviation of traffic from the target equilibrium over the whole run is controlled by the initial price error and the total measurement error. With summable measurement errors, the flows deviate from equilibrium only by a summable amount.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted linear rate, with q = √(1 − α κ), C_w = Σ_j w_j Σ_ip g_j ip² and weighted errors e_k: μ (1 − q) Σ_{n<N} ‖x(λ_n) − x*‖ ≤ √C_w (‖λ_0 − λ*‖_w + α Σ_{k<N} e_k) for every N; if κ > 0 and the errors are summable, the flow errors ‖x(λ_n) − x*‖ are summable. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_cumulative_flow_error (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j))) :
    (∀ N : ℕ, μ * (1 - Real.sqrt (1 - α * κ)) * ∑ n ∈ Finset.range N, Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤
      Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) *
        (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * ∑ k ∈ Finset.range N, Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2))) ∧
    (0 < κ → Summable (fun k => Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) →
      Summable (fun n => Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2))) := by sorry

end CarbonPricingTraffic
