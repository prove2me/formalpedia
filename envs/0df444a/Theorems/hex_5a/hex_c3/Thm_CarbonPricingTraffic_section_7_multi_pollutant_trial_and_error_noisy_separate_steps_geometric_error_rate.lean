-- Prove2me | Theorems.hex_5a.hex_c3.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_geometric_error_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_geometric_error_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:44:14.595079+00:00
-- url     : https://prove2.me/theorems/5ac34eb4-8398-5d08-8357-ddeabf79faba
-- title:
--   Noisy multi-pollutant pricing with geometrically decaying errors converges at a linear rate
-- statement:
--   **Noisy multi-pollutant pricing with geometrically decaying measurement errors converges at a linear rate.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   Starting from $\lambda^0\ge0$, the regulator observes noisy emissions $o^k$ and updates
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha w_j(o^k_j-B_j)\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. the weighted observation errors decay geometrically: for some $C$ and $\rho\ge0$,
--   $$e_k=\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}\le C\rho^k\qquad\text{for all }k .$$
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and $r=\max\{q,\rho\}$. Then:
--
--   1. for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w\le q^n\,\|\lambda^0-\lambda^*\|_w+\alpha C\,n\,r^{\,n-1} ;$$
--   2. if moreover $\kappa>0$ and $\rho<1$, then $\|\lambda^n-\lambda^*\|_w\to0$.
--
--   So errors that shrink geometrically, for example from a measurement procedure whose accuracy improves by a fixed factor each period, cost only a polynomial factor $n$: prices still converge at the linear rate $\max\{q,\rho\}$, up to that factor.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted linear rate, if the weighted observation errors satisfy e_k ≤ C ρ^k (ρ ≥ 0), then ‖λ_n − λ*‖_w ≤ q^n ‖λ_0 − λ*‖_w + α C n max(q, ρ)^(n−1) with q = √(1 − α κ); if κ > 0 and ρ < 1, then ‖λ_n − λ*‖_w → 0. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_geometric_error_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (C ρ : ℝ) (hρ : 0 ≤ ρ) (he : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤
        C * ρ ^ k) :
    (∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        α * C * n * max (Real.sqrt (1 - α * κ)) ρ ^ (n - 1)) ∧
    (0 < κ → ρ < 1 →
      Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0)) := by sorry

end CarbonPricingTraffic
