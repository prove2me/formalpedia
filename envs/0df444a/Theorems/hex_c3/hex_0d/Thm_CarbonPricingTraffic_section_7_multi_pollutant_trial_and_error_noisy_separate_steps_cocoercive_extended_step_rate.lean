-- Prove2me | Theorems.hex_c3.hex_0d.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_cocoercive_extended_step_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_cocoercive_extended_step_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:48:02.800971+00:00
-- url     : https://prove2.me/theorems/c30d2414-3395-5a3d-b651-4b3984306387
-- title:
--   Noisy weighted multi-pollutant pricing: linear rate for steps $\alpha C_w \le 2\mu$
-- statement:
--   **Noisy weighted multi-pollutant pricing converges geometrically to a neighbourhood of the equilibrium price for every step with $\alpha C_w\le2\mu$.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Fix pollutant weights $w_j>0$ and a step $\alpha>0$. The regulator does not see the exact emissions: at round $k$ it observes $o^k\in\mathbb R^J$ and updates
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha\,w_j\,(o^k_j-B_j)\bigr\},\qquad\lambda^0\ge0 .$$
--   Use the weighted norm $\|\lambda\|_w=\bigl(\sum_j\lambda_j^2/w_j\bigr)^{1/2}$ on prices and its dual norm $\|e\|_{w}^{*}=\bigl(\sum_jw_je_j^2\bigr)^{1/2}$ on emission errors. Let $C_w=\sum_jw_j\sum_{i,p}g_{j,p}^2$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha C_w\le2\mu$ and $\rho:=\alpha\kappa(2-\alpha C_w/\mu)\le1$;
--   3. the observation errors are bounded: $\|o^k-G(x(\lambda^k))\|_w^*\le V$ for all $k$.
--
--   Then, with $q=\sqrt{1-\rho}$, for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w\le q^n\|\lambda^0-\lambda^*\|_w+\alpha V\sum_{i<n}q^i .$$
--
--   The prices therefore approach $\lambda^*$ geometrically fast, up to an error of order $\alpha V/(1-q)$ caused by the measurement noise. With all weights equal to $1$, this is the noisy co-coercive linear rate for the multi-pollutant scheme of Section 7. This extends the step range from $\alpha C_w\le\mu$ to $\alpha C_w\le2\mu$; for $\kappa\ge0$ and $\alpha C_w\le\mu$ the factor $q$ is at most $\sqrt{1-\alpha\kappa}$.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- With step weights `w`, observation errors bounded by `V` in the dual weighted norm, and any step `α` with `α C_w ≤ 2μ`, multi-pollutant trial-and-error pricing satisfies `‖λⁿ - λ*‖_w ≤ qⁿ ‖λ⁰ - λ*‖_w + αV ∑_{i<n} qⁱ` with `q = √(1 - ρ)`, `ρ = ακ(2 - αC_w/μ) ≤ 1`. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_cocoercive_extended_step_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α)
    (hακ : α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (1 - α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ)) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        α * V * ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ)) ^ i := by sorry

end CarbonPricingTraffic
