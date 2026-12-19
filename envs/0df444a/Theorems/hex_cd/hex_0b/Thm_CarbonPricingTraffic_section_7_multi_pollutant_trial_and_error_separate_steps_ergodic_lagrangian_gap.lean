-- Prove2me | Theorems.hex_cd.hex_0b.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_ergodic_lagrangian_gap
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_ergodic_lagrangian_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:57:51.837927+00:00
-- url     : https://prove2.me/theorems/cd0b4b24-30df-5f2f-9177-e082c436a42d
-- title:
--   Weighted multi-pollutant pricing: Lagrangian gap of the averaged flow
-- statement:
--   This result gives a primal-recovery guarantee for multi-pollutant trial-and-error pricing with pollutant-specific step sizes. It is measured by the Lagrangian at the market equilibrium price and needs no strong monotonicity and no step-size condition.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a step weight $w_j>0$, and $\|v\|_{w^{-1}}^2=\sum_jv_j^2/w_j$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Run the projected update with any constant step $\alpha>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\},$$
--   and write
--   $$\mathcal L(y)=\Phi(y)+\sum_j\lambda^*_j\bigl(G_j(y)-B_j\bigr)$$
--   for the Lagrangian at the equilibrium price. By complementary slackness, $\mathcal L(x^*)=\Phi(x^*)$. Then:
--
--   1. every iterate satisfies $\mathcal L(x(\lambda^k))\ge\Phi(x^*)$;
--   2. for every $n\ge1$, the averaged flow $\bar x^n=\frac1n\sum_{k=0}^{n-1}x(\lambda^k)$ satisfies
--   $$n\,\bigl(\mathcal L(\bar x^n)-\Phi(x^*)\bigr)\ \le\ \frac{\|\lambda^0-\lambda^*\|_{w^{-1}}^2}{2\alpha}+\frac\alpha2\sum_{k=0}^{n-1}\sum_jw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)^2 .$$
--
--   The Lagrangian charges the equilibrium price $\lambda^*_j$ for every unit of emissions above the budget $B_j$, and credits it for every unit below. With bounded weighted excess emissions $\sum_jw_j(G_j(x(\lambda^k))-B_j)^2\le M$, the bound reads $\|\lambda^0-\lambda^*\|_{w^{-1}}^2/(2\alpha n)+\alpha M/2$, the classical subgradient primal-recovery rate. The price-corridor version of this result uses the Lagrangian normalized by $G(x^*)$ instead of $B$.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The averaged flow is written coordinatewise as `(∑ k ∈ Finset.range n, xs (lam k) ip) / n`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Primal recovery for trial-and-error pricing with steps `α w_j`: with the Lagrangian `𝓛(y) = Φ(y) + λ*·(G(y) − B)` at a market equilibrium `(λ*, x*)`, every iterate has `𝓛(x(λᵏ)) ≥ Φ(x*)`, and for every `α > 0`, `w_j > 0` and `n ≥ 1` the averaged flow satisfies `n (𝓛(x̄ⁿ) − Φ(x*)) ≤ (∑_j (λ⁰_j − λ*_j)² / w_j) / (2α) + (α/2) ∑_{k<n} ∑_j w_j (G_j(x(λᵏ)) − B_j)²` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Remark 4.1, p. 25; Section 5.3, pp. 33-34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_ergodic_lagrangian_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    (∀ k, Φ xstar ≤ Φ (xs (lam k)) + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)) ∧
    ∀ n : ℕ, 0 < n →
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
      (n : ℝ) * (Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar - B j) - Φ xstar) ≤
        (∑ j, (lam 0 j - ls j) ^ 2 / w j) / (2 * α) +
          α / 2 * ∑ k ∈ Finset.range n, ∑ j,
            w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ^ 2 := by sorry

end CarbonPricingTraffic
