-- Prove2me | Theorems.hex_81.hex_1c.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_last_iterate_cap_violation
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_last_iterate_cap_violation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:09:25.50046+00:00
-- url     : https://prove2.me/theorems/811c44ea-39ed-546d-aa98-8cf91f619d9d
-- title:
--   Weighted multi-pollutant pricing: last-iterate cap violation $O(1/\sqrt{n})$
-- statement:
--   This result bounds the violation of the emission caps at the current round of multi-pollutant trial-and-error pricing with pollutant-specific step weights. The bound is of order $1/\sqrt n$ and needs no strong response condition.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Fix weights $w_j>0$ and write $C_w=\sum_jw_j\|g_j\|^2$ and $\|\lambda\|_w^2=\sum_j\lambda_j^2/w_j$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Run the projected update with a constant step $\alpha>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   If $\alpha C_w\le\mu$, then for every $n\ge0$,
--   $$\alpha^2(n+1)\,\sum_jw_j\bigl(G_j(x(\lambda^n))-B_j\bigr)_+^2\ \le\ 2\,\|\lambda^0-\lambda^*\|_w^2,$$
--   where $t_+=\max\{0,t\}$.
--
--   Thus the emissions produced at the prices of round $n$ exceed the caps by at most $O(1/\sqrt n)$ in the weighted Euclidean sense, for the last round itself rather than on average. Pollutants whose emissions are below their caps contribute nothing.
--
--   **Formalization Note.** Weighted norms are written as sums of squares divided by $w_j$. Emissions are `Inst.totalExt (Inst.constExt g) j`, and $t_+$ is `max 0 t`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For step weights `w`, `α C_w ≤ μ` and a market equilibrium `λ*`, the emissions at the prices of round `n` satisfy `α²(n + 1) ∑_j w_j (G_j - B_j)₊² ≤ 2 ‖λ⁰ - λ*‖²_w`. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_last_iterate_cap_violation (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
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
    ∀ n : ℕ, ((n : ℝ) + 1) * α ^ 2 * ∑ j, w j * (max 0 (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j)) ^ 2 ≤
      2 * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by sorry

end CarbonPricingTraffic
