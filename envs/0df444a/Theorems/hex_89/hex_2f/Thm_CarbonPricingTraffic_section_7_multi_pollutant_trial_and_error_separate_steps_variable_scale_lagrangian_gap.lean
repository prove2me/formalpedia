-- Prove2me | Theorems.hex_89.hex_2f.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_lagrangian_gap
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_lagrangian_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:14:48.407217+00:00
-- url     : https://prove2.me/theorems/892f6116-50e9-5d1a-b6b9-a62425fb9519
-- title:
--   Weighted steps with variable scale: Lagrangian gap of the weighted average flow
-- statement:
--   This result extends the Lagrangian-gap primal recovery of multi-pollutant trial-and-error pricing to pollutant-specific steps $\eta_kw_j$. The weights $w_j>0$ are fixed, and the scale $\eta_k>0$ may change from round to round.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a step weight $w_j>0$; write $\|v\|_{w^{-1}}^2=\sum_jv_j^2/w_j$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Run the projected update with step scales $\eta_k>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\eta_kw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\},$$
--   and write $\mathcal L(y)=\Phi(y)+\sum_j\lambda^*_j(G_j(y)-B_j)$ for the Lagrangian at the equilibrium price. Then:
--
--   1. every iterate satisfies $\mathcal L(x(\lambda^k))\ge\Phi(x^*)$;
--   2. for every $n\ge1$, with $A_n=\sum_{k=0}^{n-1}\eta_k$ and the step-weighted average $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\eta_k\,x(\lambda^k)$,
--   $$A_n\,\bigl(\mathcal L(\bar x^n)-\Phi(x^*)\bigr)\ \le\ \frac{\|\lambda^0-\lambda^*\|_{w^{-1}}^2}{2}+\frac12\sum_{k=0}^{n-1}\eta_k^2\sum_jw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)^2 .$$
--
--   With bounded weighted excess emissions $\sum_jw_j(G_j(x(\lambda^k))-B_j)^2\le M$, the gap is at most $\bigl(\|\lambda^0-\lambda^*\|_{w^{-1}}^2+M\sum_{k<n}\eta_k^2\bigr)/(2A_n)$. It tends to $0$ whenever $\sum_k\eta_k=\infty$ and $\eta_k\to0$. With $\eta_k=c/\sqrt{k+1}$ it is $O(\log n/\sqrt n)$. A constant scale $\eta_k=\alpha$ recovers the constant-step weighted Lagrangian gap, and $w_j=1$ recovers the variable-step Lagrangian gap.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The weighted average is written coordinatewise as `(∑ k ∈ Finset.range n, η k * xs (lam k) ip) / A`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing with steps `η_k w_j > 0`: every iterate satisfies `Φ(x*) ≤ L(x(λᵏ))` for the Lagrangian `L = Φ + ⟨λ*, G − B⟩`, and the step-weighted average flow satisfies `A_n (L(x̄ⁿ) − Φ(x*)) ≤ ½ ‖λ⁰ − λ*‖²_{w⁻¹} + ½ ∑_{k<n} η_k² ∑_j w_j (G_j(x(λᵏ)) − B_j)²`, where `A_n = ∑_{k<n} η_k` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_lagrangian_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    (∀ k, Φ xstar ≤ Φ (xs (lam k)) + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)) ∧
    ∀ n : ℕ, 0 < n →
      let A : ℝ := ∑ k ∈ Finset.range n, η k
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, η k * xs (lam k) ip) / A
      A * (Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar - B j) - Φ xstar) ≤
        (∑ j, (lam 0 j - ls j) ^ 2 / w j) / 2 +
          (∑ k ∈ Finset.range n, η k ^ 2 * ∑ j,
            w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ^ 2) / 2 := by sorry

end CarbonPricingTraffic
