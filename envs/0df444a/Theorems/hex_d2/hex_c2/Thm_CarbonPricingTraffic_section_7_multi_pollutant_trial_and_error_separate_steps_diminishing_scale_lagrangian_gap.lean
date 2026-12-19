-- Prove2me | Theorems.hex_d2.hex_c2.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_diminishing_scale_lagrangian_gap
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_diminishing_scale_lagrangian_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:44:39.891391+00:00
-- url     : https://prove2.me/theorems/d2c29e95-dc7f-5c45-9036-19389225dab1
-- title:
--   Horizon-free Lagrangian gap for multi-pollutant pricing with pollutant-specific diminishing steps
-- statement:
--   **Pollutant-specific step sizes.** This result gives an explicit, horizon-free rate for the Lagrangian gap of multi-pollutant trial-and-error pricing with the pollutant-specific diminishing steps $\alpha_kw_j=c\,w_j/\sqrt{k+1}$, where $w_j>0$ are fixed weights. The step-weighted average flow is $O(\log n/\sqrt n)$-optimal for the Lagrangian at the market equilibrium price. No strong monotonicity or step-size condition is needed.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Assume the weighted squared excess emissions are bounded, $\sum_jw_j(G_j(x(\lambda))-B_j)^2\le M$ for all $\lambda\ge0$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Let $c>0$ and run the projected update with steps $c\,w_j/\sqrt{k+1}$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\Bigl\{0,\ \lambda^k_j+\frac{c\,w_j}{\sqrt{k+1}}\bigl(G_j(x(\lambda^k))-B_j\bigr)\Bigr\}.$$
--   Write $\mathcal L(y)=\Phi(y)+\sum_j\lambda^*_j(G_j(y)-B_j)$ for the Lagrangian at the equilibrium price; by complementary slackness $\mathcal L(x^*)=\Phi(x^*)$. For $n\ge1$ let $\alpha_k=c/\sqrt{k+1}$, $A_n=\sum_{k=0}^{n-1}\alpha_k$ and $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$. Then
--   $$\mathcal L(\bar x^n)-\Phi(x^*)\ \le\ \frac{\sum_j(\lambda^0_j-\lambda^*_j)^2/w_j+c^2M\,(1+\log n)}{2c\sqrt n}.$$
--
--   Each iterate satisfies $\mathcal L(x(\lambda^k))\ge\Phi(x^*)$, so this bounds the deviation of the averaged flow from Lagrangian optimality at every round, without knowing the horizon. The price error and the excess emissions are measured in the dual pair of weighted norms matched to the step sizes. With $w\equiv1$ this is the common-step result.
--
--   **Formalization Note.** Weighted norms are written as weighted sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The step-weighted average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`, and $\log$ is the natural logarithm `Real.log`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing with steps c w_j/√(k+1) has step-weighted average flows whose Lagrangian gap is at most (Σ_j (λ⁰_j − λ*_j)²/w_j + c² M (1 + log n)) / (2 c √n). -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_diminishing_scale_lagrangian_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (M : ℝ) (hM : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 ≤ M)
    (c : ℝ) (hc : 0 < c)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar - B j) - Φ xstar ≤
        (∑ j, (lam 0 j - ls j) ^ 2 / w j + c ^ 2 * M * (1 + Real.log n)) /
          (2 * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
