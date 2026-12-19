-- Prove2me | Theorems.hex_5a.hex_4e.Thm_CarbonPricingTraffic_section_7_multi_pollutant_separate_steps_noisy_residual_error_bound
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_separate_steps_noisy_residual_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:22:53.038084+00:00
-- url     : https://prove2.me/theorems/5a4e3dd2-0ac2-55a5-8d50-733d5424a950
-- title:
--   Weighted multi-pollutant pricing: a price-error certificate from noisy observations
-- statement:
--   **Weighted multi-pollutant pricing: a price-error certificate from noisy emission observations.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Fix pollutant weights $w_j>0$ and a step $\alpha>0$. Use the weighted norm $\|\lambda\|_w^2=\sum_j\lambda_j^2/w_j$ on prices and its dual $\|e\|_w^{*2}=\sum_jw_je_j^2$ on emission errors, and set $C_w=\sum_jw_j\sum_{i,p}g_{j,p}^2$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   At a price vector $\lambda\ge0$, the regulator observes emissions $o$ with $\|o-G(x(\lambda))\|_w^*\le V$, and computes the tentative weighted update
--   $$\tilde P(\lambda)_j=\max\{0,\ \lambda_j+\alpha w_j(o_j-B_j)\}.$$
--   Then, with $q=\sqrt{1-\alpha\kappa}$,
--   $$(1-q)\,\|\lambda-\lambda^*\|_w\ \le\ \|\lambda-\tilde P(\lambda)\|_w+\alpha V .$$
--
--   This gives a stopping rule for weighted trial-and-error pricing that uses only noisy observations.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy weighted residual certificate: under the hypotheses of the weighted linear rate, if `√(Σ_j w_j (o_j − G_j(x(λ)))²) ≤ V` and `P̃(λ)_j = max(0, λ_j + α w_j (o_j − B_j))`, then `(1 − √(1 − α κ)) ‖λ − λ*‖_w ≤ ‖λ − P̃(λ)‖_w + α V`. -/
theorem section_7_multi_pollutant_separate_steps_noisy_residual_error_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) (o : J → ℝ) (V : ℝ)
    (hV : Real.sqrt (∑ j, w j * (o j - Inst.totalExt (Inst.constExt g) j (xs l)) ^ 2) ≤ V) :
    (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ≤
      Real.sqrt (∑ j, (l j - max 0 (l j + α * w j * (o j - B j))) ^ 2 / w j) + α * V := by sorry

end CarbonPricingTraffic
