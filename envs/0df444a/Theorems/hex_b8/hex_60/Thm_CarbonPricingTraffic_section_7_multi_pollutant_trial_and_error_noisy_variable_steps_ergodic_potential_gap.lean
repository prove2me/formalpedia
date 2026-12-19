-- Prove2me | Theorems.hex_b8.hex_60.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_variable_steps_ergodic_potential_gap
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_variable_steps_ergodic_potential_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:52:04.045193+00:00
-- url     : https://prove2.me/theorems/b8600f62-c035-5f15-86f8-1175daf0ed1c
-- title:
--   Noisy measurements, variable steps: ergodic potential gap of the weighted average flow
-- statement:
--   This result is the noisy-measurement version of the variable-step ergodic potential gap for multi-pollutant trial-and-error pricing. The regulator updates prices from observed emission vectors instead of the true emissions. The bound on the potential value of the step-weighted average flow then has one extra term: the step-weighted correlation between the prices and the measurement errors. It needs no strong monotonicity, no step-size condition and no assumption on the noise.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   In round $k$ the regulator observes an arbitrary emission vector $o^k\in\mathbb R^J$ (a measurement of $G(x(\lambda^k))$) and runs the projected update with any steps $\alpha_k>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha_k\bigl(o^k_j-B_j\bigr)\bigr\}.$$
--   Let $A_n=\sum_{k=0}^{n-1}\alpha_k$, and let
--   $$\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$$
--   be the step-weighted average of the first $n$ equilibrium flows. Then for every $n\ge1$,
--   $$A_n\bigl(\Phi(\bar x^n)-\Phi(x^*)\bigr)\ \le\ \frac{\|\lambda^0\|^2}{2}+\frac12\sum_{k=0}^{n-1}\alpha_k^2\,\bigl\|o^k-B\bigr\|^2+\sum_{k=0}^{n-1}\alpha_k\,\bigl\langle\lambda^k,\ o^k-G(x(\lambda^k))\bigr\rangle .$$
--
--   The benchmark $\Phi(x^*)$ is the optimal value of the Lagrangian dual of minimizing $\Phi$ over $F$ subject to $G_j\le B_j$, so the bound measures how far the averaged flow is from this optimum in the regulator's potential. With exact measurements ($o^k=G(x(\lambda^k))$) the last term vanishes and the bound is the noise-free variable-step ergodic potential gap. In general, by Cauchy–Schwarz the last term is at most $\sum_k\alpha_k\|\lambda^k\|\,\|o^k-G(x(\lambda^k))\|$. So if the prices stay bounded and the step-weighted measurement errors are summable, noise adds only $O(1)$ to the right-hand side, and the averaged potential gap still tends to $0$ whenever $\sum_k\alpha_k=\infty$ and $\alpha_k\to0$.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The observations are an arbitrary sequence `obs`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The averaged flow is written coordinatewise as `(∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A`. The complementary slackness hypothesis is kept to match the definition of a market equilibrium. The proof does not use it.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing from arbitrary emission observations `obs` with arbitrary variable steps `α_k > 0`: the step-weighted average flow `x̄ⁿ = A_n⁻¹ ∑_{k<n} α_k x(λᵏ)` satisfies `A_n (Φ(x̄ⁿ) − Φ(x*)) ≤ ‖λ⁰‖² / 2 + ½ ∑_{k<n} α_k² ‖obs_k − B‖² + ∑_{k<n} α_k ⟨λᵏ, obs_k − G(x(λᵏ))⟩`, where `A_n = ∑_{k<n} α_k` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_noisy_variable_steps_ergodic_potential_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α k * (obs k j - B j))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, α k
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A
      A * (Φ xbar - Φ xstar) ≤ (∑ j, lam 0 j ^ 2) / 2 +
        (∑ k ∈ Finset.range n, α k ^ 2 * ∑ j, (obs k j - B j) ^ 2) / 2 +
        ∑ k ∈ Finset.range n, α k * ∑ j, lam k j *
          (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) := by sorry

end CarbonPricingTraffic
