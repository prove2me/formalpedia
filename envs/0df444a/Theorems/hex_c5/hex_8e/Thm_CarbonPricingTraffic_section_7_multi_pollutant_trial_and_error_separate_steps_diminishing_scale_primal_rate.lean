-- Prove2me | Theorems.hex_c5.hex_8e.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_diminishing_scale_primal_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_diminishing_scale_primal_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:19:50.571385+00:00
-- url     : https://prove2.me/theorems/c58ec594-d7c4-575a-a154-0539c06ed7c2
-- title:
--   Weighted diminishing steps $c\,w_j/\sqrt{k+1}$: $O(\log n/\sqrt n)$ potential gap and $O(1/\sqrt n)$ budget violation
-- statement:
--   This result gives explicit, horizon-free rates for multi-pollutant trial-and-error pricing with a separate step weight $w_j$ for each credit market with the diminishing steps $\alpha_k=c/\sqrt{k+1}$. At every round $n$, the step-weighted average flow is $O(\log n/\sqrt n)$-optimal in the regulator's potential and violates every emission budget by $O(1/\sqrt n)$. The regulator does not need to know the horizon in advance.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), and let $\Phi$ be a convex potential of $\tau$. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Assume the weighted squared excess emissions of these flows are bounded, $\sum_jw_j(G_j(x(\lambda))-B_j)^2\le M$ for all $\lambda\ge0$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Let $c>0$ with $cC_w\le\mu$, and run the projected update with steps $\alpha_kw_j$, $\alpha_k=c/\sqrt{k+1}$, from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\Bigl\{0,\ \lambda^k_j+\frac{c\,w_j}{\sqrt{k+1}}\bigl(G_j(x(\lambda^k))-B_j\bigr)\Bigr\}.$$
--   For $n\ge1$ let $A_n=\sum_{k=0}^{n-1}\alpha_k$ and let
--   $$\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$$
--   be the step-weighted average flow. Then:
--
--   1. $\bar x^n$ is feasible;
--   2. the potential gap satisfies
--   $$\Phi(\bar x^n)-\Phi(x^*)\ \le\ \frac{\|\lambda^0\|_w^2+c^2M\,(1+\log n)}{2c\sqrt n};$$
--   3. for every pollutant $j$,
--   $$\sqrt{w_j}\,\bigl(G_j(\bar x^n)-B_j\bigr)\ \le\ \frac{2\,\|\lambda^0-\lambda^*\|_w}{c\sqrt n}.$$
--
--   Compared with a constant step tuned to a known horizon, which gives $O(1/\sqrt n)$ for both quantities, the diminishing steps lose only a logarithmic factor in the potential gap and nothing in the budget violation. In exchange the guarantees hold at every round. With $w\equiv1$ this is the diminishing-step primal rate for a common step.
--
--   **Formalization Note.** Norms are written as (weighted) sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The step for pollutant $j$ is `c / Real.sqrt ((k : ℝ) + 1) * w j`. The step-weighted average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`, and $\log$ is the natural logarithm `Real.log`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing with weighted diminishing steps `c / √(k+1) · w_j`, `c ∑_j w_j ‖g_j‖² ≤ μ`, and weighted squared excess emissions `∑_j w_j (G_j − B_j)² ≤ M`: for every `n ≥ 1` the scale-weighted average flow `x̄ⁿ` is feasible, `Φ(x̄ⁿ) − Φ(x*) ≤ (‖λ⁰‖_w² + c² M (1 + log n)) / (2 c √n)` and `√w_j (G_j(x̄ⁿ) − B_j) ≤ 2 ‖λ⁰ − λ*‖_w / (c √n)` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_diminishing_scale_primal_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (M : ℝ) (hM : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2 ≤ M)
    (c : ℝ) (hc : 0 < c) (hcC : c * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      xbar ∈ N.feasible ∧
      Φ xbar - Φ xstar ≤
        (∑ j, lam 0 j ^ 2 / w j + c ^ 2 * M * (1 + Real.log n)) / (2 * c * Real.sqrt n) ∧
      ∀ j, Real.sqrt (w j) * (Inst.totalExt (Inst.constExt g) j xbar - B j) ≤
        2 * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) / (c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
