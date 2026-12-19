-- Prove2me | Theorems.hex_c7.hex_19.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_diminishing_scale_budget_violation
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_diminishing_scale_budget_violation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:36:38.442994+00:00
-- url     : https://prove2.me/theorems/c719dfde-734c-587a-bb8f-3cf1e6dc892e
-- title:
--   Noisy measurements, weighted diminishing steps: budget excess of pollutant $j$ is $O(1/\sqrt{w_j n})$
-- statement:
--   This result gives an explicit, horizon-free rate for the budget violation of the averaged flow in multi-pollutant trial-and-error pricing with pollutant-specific step weights $w_j$ and the diminishing scale $c/\sqrt{k+1}$, when the regulator only observes noisy emission measurements. If the step-weighted measurement errors have bounded total $S$, then the scale-weighted average flow is feasible and exceeds the budget of pollutant $j$ by at most $O\bigl(1/(\sqrt{w_j}\sqrt n)\bigr)$.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Let $c>0$ with $cC_w\le2\mu$. In round $k$ the regulator observes an emission vector $o^k\in\mathbb R^J$ (a noisy measurement of $G(x(\lambda^k))$) and runs the projected update from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\Bigl\{0,\ \lambda^k_j+\frac{c\,w_j}{\sqrt{k+1}}\bigl(o^k_j-B_j\bigr)\Bigr\}.$$
--   Assume the weighted measurement errors $\nu_k=\bigl(\sum_jw_j(o^k_j-G_j(x(\lambda^k)))^2\bigr)^{1/2}$ satisfy, for every $n$,
--   $$\sum_{k=0}^{n-1}\frac{c}{\sqrt{k+1}}\,\nu_k\ \le\ S .$$
--   For $n\ge1$ let $\alpha_k=c/\sqrt{k+1}$, $A_n=\sum_{k=0}^{n-1}\alpha_k$ and $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$. Then $\bar x^n\in F$, and for every pollutant $j$,
--   $$\sqrt{w_j}\,\bigl(G_j(\bar x^n)-B_j\bigr)\ \le\ \frac{2\bigl(\|\lambda^0-\lambda^*\|_w+S\bigr)}{c\sqrt n}.$$
--
--   A larger weight $w_j$ makes the price of pollutant $j$ react faster, and the guaranteed excess over its budget shrinks like $1/\sqrt{w_j}$. With $w\equiv1$ this is the noisy diminishing-step budget-violation rate. The averaged traffic pattern therefore meets every emission cap up to a vanishing excess, even though the prices are driven by noisy measurements.
--
--   **Formalization Note.** Norms are written as `Real.sqrt` of (weighted) sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The observations are an arbitrary sequence `obs`. The step for pollutant $j$ is `c / Real.sqrt ((k : ℝ) + 1) * w j`, and the average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing from noisy observations `obs` with steps `c / √(k+1) · w_j`, `c ∑_j w_j ‖g_j‖² ≤ 2μ`, and weighted observation errors `∑_{k<n} c/√(k+1) · ν_k ≤ S`, `ν_k = (∑_j w_j (obs_kj − G_j(x(λᵏ)))²)^{1/2}`: for every `n ≥ 1` the scale-weighted average flow `x̄ⁿ` is feasible and `√w_j (G_j(x̄ⁿ) − B_j) ≤ 2 (‖λ⁰ − λ*‖_w + S) / (c √n)` for every pollutant `j`, with `‖v‖_w² = ∑_j v_j² / w_j` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_diminishing_scale_budget_violation (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (c : ℝ) (hc : 0 < c) (hcC : c * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j * (obs k j - B j)))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      xbar ∈ N.feasible ∧
      ∀ j, Real.sqrt (w j) * (Inst.totalExt (Inst.constExt g) j xbar - B j) ≤
        2 * (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) / (c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
