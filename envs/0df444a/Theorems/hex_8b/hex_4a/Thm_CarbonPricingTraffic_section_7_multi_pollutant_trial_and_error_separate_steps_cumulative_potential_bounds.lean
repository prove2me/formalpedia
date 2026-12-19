-- Prove2me | Theorems.hex_8b.hex_4a.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_cumulative_potential_bounds
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_cumulative_potential_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:52:15.93372+00:00
-- url     : https://prove2.me/theorems/8b4a30d4-6967-5623-baf6-f24e3af4a1d9
-- title:
--   Weighted multi-pollutant pricing: two-sided cumulative potential bounds
-- statement:
--   This result brackets the cumulative potential excess of the equilibrium flows produced by multi-pollutant trial-and-error pricing with pollutant-specific step sizes, from both sides.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), and let $\Phi$ be a convex potential of $\tau$. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_{w^{-1}}^2=\sum_jv_j^2/w_j$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Run the projected update with a constant step $\alpha>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\},$$
--   and write $S_n=\sum_{k=0}^{n-1}\bigl(\Phi(x(\lambda^k))-\Phi(x^*)\bigr)$. If $\alpha C_w\le\mu$, then for every $n\ge0$,
--   $$-2\Bigl(\sum_j\frac{\lambda^*_j}{\sqrt{w_j}}\Bigr)\|\lambda^0-\lambda^*\|_{w^{-1}}\ \le\ \alpha\,S_n\ \le\ \frac{\|\lambda^0\|_{w^{-1}}^2}2+\frac{\alpha^2}2\sum_{k=0}^{n-1}\sum_jw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)^2 .$$
--
--   Dividing by $\alpha n$, the average potential value $\frac1n\sum_{k<n}\Phi(x(\lambda^k))$ can fall below the equilibrium value $\Phi(x^*)$ by at most $O(1/n)$. This is possible only because the iterates may violate the budgets. It exceeds $\Phi(x^*)$ by at most $\|\lambda^0\|_{w^{-1}}^2/(2\alpha n)$ plus $\alpha/2$ times the mean weighted squared excess emissions. The lower bound has no counterpart for the averaged flow $\bar x^n$ by itself, since Jensen's inequality runs the other way.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Two-sided bounds on the cumulative potential excess `S_n = ∑_{k<n} (Φ(x(λᵏ)) − Φ(x*))` of trial-and-error pricing with steps `α w_j`: for `α C_w ≤ μ` and a market equilibrium `(λ*, x*)`, `−2 (∑_j λ*_j √(1/w_j)) ‖λ⁰ − λ*‖_{w⁻¹} ≤ α S_n ≤ ‖λ⁰‖²_{w⁻¹} / 2 + (α² / 2) ∑_{k<n} ∑_j w_j (G_j(x(λᵏ)) − B_j)²` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Remark 4.1, p. 25; Section 5.3, pp. 33-34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_cumulative_potential_bounds (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ,
      -(2 * (∑ j, ls j * Real.sqrt (1 / w j)) * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j)) ≤
        α * ∑ k ∈ Finset.range n, (Φ (xs (lam k)) - Φ xstar) ∧
      α * ∑ k ∈ Finset.range n, (Φ (xs (lam k)) - Φ xstar) ≤
        (∑ j, lam 0 j ^ 2 / w j) / 2 + α ^ 2 / 2 * ∑ k ∈ Finset.range n, ∑ j,
          w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ^ 2 := by sorry

end CarbonPricingTraffic
