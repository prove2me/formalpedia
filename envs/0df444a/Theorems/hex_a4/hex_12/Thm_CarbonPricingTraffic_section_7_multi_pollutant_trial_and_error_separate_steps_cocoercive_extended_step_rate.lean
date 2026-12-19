-- Prove2me | Theorems.hex_a4.hex_12.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_cocoercive_extended_step_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_cocoercive_extended_step_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:45:19.878998+00:00
-- url     : https://prove2.me/theorems/a4129926-521f-5153-ab2b-df6d851b2b0b
-- title:
--   Weighted multi-pollutant pricing: linear rate for steps $\alpha C_w \le 2\mu$
-- statement:
--   **Linear convergence rate of multi-pollutant trial-and-error pricing with pollutant-specific step weights, for every step with $\alpha C_w\le2\mu$.**
--
--   Consider a traffic network with path flows $x$, a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$), and $J$ pollutants. Pollutant $j$ is emitted at constant rate $g_{j,p}$ on path $p$, so the total emission is $G_j(x)=\sum_{i,p} g_{j,p}\,x_{i,p}$, and its cap is $B_j$. For a price vector $\lambda\ge 0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge 0$ be an equilibrium price with equilibrium flow $x^*$: emissions satisfy the caps, $G_j(x^*)\le B_j$, with complementary slackness $\lambda^*_j\,(B_j-G_j(x^*))=0$.
--
--   Fix pollutant weights $w_j>0$ and a step size $\alpha>0$. Starting from $\lambda^0\ge 0$, the prices are updated by the projected trial-and-error rule
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha\,w_j\,\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   Measure distances in the weighted norm $\|\lambda\|_w^2=\sum_j \lambda_j^2/w_j$, and set $C_w=\sum_j w_j\sum_{i,p} g_{j,p}^2$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for every $\lambda\ge 0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\,\|\lambda-\lambda^*\|_w^2;$$
--   2. $\alpha C_w\le2\mu$;
--   3. $\rho\le1$, where $\rho=\alpha\kappa\bigl(2-\alpha C_w/\mu\bigr)$.
--
--   Then the iterates converge linearly: for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w^2\le(1-\rho)^n\,\|\lambda^0-\lambda^*\|_w^2 .$$
--
--   This extends the admissible step range of the weighted scheme from $\alpha C_w\le\mu$ to $\alpha C_w\le2\mu$, the classical range for projected gradient methods with co-coercive operators. The best factor this bound gives, $1-\kappa\mu/C_w$, is attained at $\alpha=\mu/C_w$. With all weights equal to $1$ it reduces to the unweighted extended-step rate.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. The strong-monotonicity estimate for the equilibrium flow map comes from the platform's Lemma 4.1 (`lemma_4_1_strongly_monotone_lipschitz`).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For every step `α` with `α C_w ≤ 2μ`, weighted multi-pollutant trial-and-error pricing satisfies `‖λⁿ - λ*‖²_w ≤ (1 - ρ)ⁿ ‖λ⁰ - λ*‖²_w` with `ρ = ακ(2 - αC_w/μ)`, provided `ρ ≤ 1`. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_cocoercive_extended_step_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤
      (1 - α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ)) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by sorry

end CarbonPricingTraffic
