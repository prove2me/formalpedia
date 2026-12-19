-- Prove2me | Theorems.hex_c0.hex_aa.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_convergent_budget_schedule
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_convergent_budget_schedule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:26:16.944614+00:00
-- url     : https://prove2.me/theorems/c0aa4e7d-39dd-58c2-aa63-23c36fa1f098
-- title:
--   Under strong monotonicity, multi-pollutant pricing against a cap B_k → B (not necessarily summably) converges to the equilibrium price for B
-- statement:
--   **Under the strong-monotonicity hypotheses of the linear rate, multi-pollutant pricing against a time-varying cap $B_k\to B$ converges to the equilibrium price for $B$; the deviations $B_k-B$ need not be summable.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and the limit caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   In period $k$ the regulator enforces the budget $B_k\in\mathbb R^J$. Starting from $\lambda^0\ge0$, it observes the true emissions and updates
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_{k,j}\bigr)\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm, with $\kappa>0$: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. the budgets converge to $B$ in the weighted norm:
--   $$\Bigl(\sum_jw_j\bigl(B_{k,j}-B_j\bigr)^2\Bigr)^{1/2}\longrightarrow0\qquad(k\to\infty).$$
--
--   Then $\|\lambda^n-\lambda^*\|_w\to0$; in particular $\lambda^n\to\lambda^*$.
--
--   Without strong monotonicity, tracking a phased-in cap is known when the deviations $B_k-B$ are summable. Under the strong-monotonicity hypothesis of the linear rate the iteration contracts and forgets old budgets geometrically, so any schedule that converges to $B$ suffices, for example $B_k=B+c/k$.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted linear rate with κ > 0, trial-and-error pricing λ_{k+1,j} = max(0, λ_kj + α w_j (G_j(x(λ_k)) − B_kj)) against budgets with √(Σ_j w_j (B_kj − B_j)²) → 0 satisfies ‖λ_n − λ*‖_w → 0 and λ_n → λ*, where λ* is an equilibrium price for B. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_convergent_budget_schedule (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (Bs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - Bs k j)))
    (hBs : Filter.Tendsto (fun k => Real.sqrt (∑ j, w j * (Bs k j - B j) ^ 2))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds ls) := by sorry

end CarbonPricingTraffic
