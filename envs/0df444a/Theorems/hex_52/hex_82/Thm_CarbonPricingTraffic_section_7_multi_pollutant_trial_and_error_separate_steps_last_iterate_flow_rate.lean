-- Prove2me | Theorems.hex_52.hex_82.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_last_iterate_flow_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_last_iterate_flow_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:17:00.681036+00:00
-- url     : https://prove2.me/theorems/5282721a-1dfe-5961-9011-e0d0ea283362
-- title:
--   Multi-pollutant pricing with weighted steps: last-iterate flow convergence rate
-- statement:
--   This result gives a last-iterate convergence rate for the equilibrium flows under multi-pollutant trial-and-error pricing with a separate step weight for each credit market. No strong response condition is needed.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Run the projected update with constant steps $\alpha w_j$ ($\alpha>0$) from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   If $\alpha C_w\le\mu$, then for every $n\ge0$,
--   $$(n+1)\,\Bigl(\alpha\mu\,\|x(\lambda^n)-x^*\|^2\Bigr)^2\ \le\ 24\,\|\lambda^0-\lambda^*\|_w^4 .$$
--
--   Equivalently, $\|x(\lambda^n)-x^*\|^2\le\sqrt{24}\,\|\lambda^0-\lambda^*\|_w^2/(\alpha\mu\sqrt{n+1})$. The flows of the current round therefore converge to the equilibrium flow at rate $O(n^{-1/4})$ in norm. This holds for the last round itself, not only on average, and without the response modulus $\kappa$ of the linear-rate results. With $w\equiv1$ this is the last-iterate flow rate for a common step.
--
--   **Formalization Note.** Norms are written as sums of squares; $\|\lambda^0-\lambda^*\|_w^4$ is the square of $\sum_j(\lambda^0_j-\lambda^*_j)^2/w_j$. The step for pollutant $j$ is `α * w j`. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For steps `α w_j` with `α ∑_j w_j ‖g_j‖² ≤ μ` and a market equilibrium `(λ*, x*)`, the flows of round `n` satisfy `(n + 1) (αμ ‖x(λⁿ) − x*‖²)² ≤ 24 ‖λ⁰ − λ*‖_w⁴` with `‖v‖_w² = ∑_j v_j² / w_j` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_last_iterate_flow_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    ∀ n : ℕ, ((n : ℝ) + 1) * (α * μ * ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ^ 2 ≤
      24 * (∑ j, (lam 0 j - ls j) ^ 2 / w j) ^ 2 := by sorry

end CarbonPricingTraffic
