-- Prove2me | Theorems.hex_5f.hex_b2.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_diminishing_steps_lagrangian_gap
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_diminishing_steps_lagrangian_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:30:19.525483+00:00
-- url     : https://prove2.me/theorems/5fb283e7-3235-5d8c-a12d-fe5ed2a87c6d
-- title:
--   Diminishing steps $c/\sqrt{k+1}$: Lagrangian gap $O(\log n/\sqrt n)$
-- statement:
--   This result gives an explicit, horizon-free rate for the Lagrangian gap of multi-pollutant trial-and-error pricing with the diminishing steps $\alpha_k=c/\sqrt{k+1}$. The step-weighted average flow is $O(\log n/\sqrt n)$-optimal for the Lagrangian at the market equilibrium price. No strong monotonicity or step-size condition is needed.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Assume the squared excess emissions are bounded, $\sum_j(G_j(x(\lambda))-B_j)^2\le M$ for all $\lambda\ge0$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Let $c>0$ and run the projected update with steps $\alpha_k=c/\sqrt{k+1}$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\Bigl\{0,\ \lambda^k_j+\frac{c}{\sqrt{k+1}}\bigl(G_j(x(\lambda^k))-B_j\bigr)\Bigr\}.$$
--   Write $\mathcal L(y)=\Phi(y)+\sum_j\lambda^*_j(G_j(y)-B_j)$ for the Lagrangian at the equilibrium price; by complementary slackness $\mathcal L(x^*)=\Phi(x^*)$. For $n\ge1$ let $A_n=\sum_{k=0}^{n-1}\alpha_k$ and let $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$. Then
--   $$\mathcal L(\bar x^n)-\Phi(x^*)\ \le\ \frac{\|\lambda^0-\lambda^*\|^2+c^2M\,(1+\log n)}{2c\sqrt n}.$$
--
--   Each iterate satisfies $\mathcal L(x(\lambda^k))\ge\Phi(x^*)$, so this bounds the deviation of the averaged flow from Lagrangian optimality at every round, without knowing the horizon.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The step-weighted average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`, and $\log$ is the natural logarithm `Real.log`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing with diminishing steps `α_k = c / √(k+1)` and squared excess emissions bounded by `M`: for every `n ≥ 1` the step-weighted average flow satisfies `L(x̄ⁿ) − Φ(x*) ≤ (‖λ⁰ − λ*‖² + c² M (1 + log n)) / (2 c √n)` for the Lagrangian `L = Φ + ⟨λ*, G − B⟩` at a market equilibrium (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_diminishing_steps_lagrangian_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (M : ℝ) (hM : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 ≤ M)
    (c : ℝ) (hc : 0 < c)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt ((k : ℝ) + 1) *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar - B j) - Φ xstar ≤
        (∑ j, (lam 0 j - ls j) ^ 2 + c ^ 2 * M * (1 + Real.log n)) / (2 * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
