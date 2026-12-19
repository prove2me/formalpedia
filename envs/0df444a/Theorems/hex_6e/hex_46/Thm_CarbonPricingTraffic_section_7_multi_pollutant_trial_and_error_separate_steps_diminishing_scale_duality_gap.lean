-- Prove2me | Theorems.hex_6e.hex_46.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_diminishing_scale_duality_gap
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_diminishing_scale_duality_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:22:53.24105+00:00
-- url     : https://prove2.me/theorems/6e468386-65e9-5f0e-96f3-bec539e582e2
-- title:
--   Weighted diminishing steps $c\,w_j/\sqrt{k+1}$: duality gap $O(1/\sqrt n)$
-- statement:
--   This result gives an explicit, horizon-free rate for the duality gap of multi-pollutant trial-and-error pricing with pollutant-specific step weights $w_j$ and the diminishing scale $\alpha_k=c/\sqrt{k+1}$. The dual values of the prices approach the regulator's optimal potential value at rate $O(1/\sqrt n)$.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), and let $\Phi$ be a convex potential of $\tau$. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$. The dual function is
--   $$\psi(\lambda)=\inf_{y\in F}\Bigl(\Phi(y)+\sum_j\lambda_jG_j(y)\Bigr)-\sum_j\lambda_jB_j ,\qquad \lambda\in\mathbb R^J .$$
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Let $c>0$ with $2cC_w\le\mu$, and run the projected update with steps $\alpha_kw_j$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\Bigl\{0,\ \lambda^k_j+\frac{c\,w_j}{\sqrt{k+1}}\bigl(G_j(x(\lambda^k))-B_j\bigr)\Bigr\}.$$
--   Then for every $n\ge1$,
--   $$0\ \le\ \Phi(x^*)-\psi(\lambda^n)\ \le\ \frac{\|\lambda^0-\lambda^*\|_w^2}{2c\sqrt n}.$$
--
--   By strong duality $\Phi(x^*)=\psi(\lambda^*)$ is the maximum of $\psi$ over $\lambda\ge0$. The bound therefore says that the prices are $O(1/\sqrt n)$-optimal for the dual problem at every round, without knowing the horizon. With a constant step the dual gap decays like $O(1/n)$, so diminishing steps trade speed for robustness. With $w\equiv1$ this is the duality-gap rate for a common step.
--
--   **Formalization Note.** Norms are written as (weighted) sums of squares. The step for pollutant $j$ is `c / Real.sqrt ((k : ℝ) + 1) * w j`. Emissions are `Inst.totalExt (Inst.constExt g) j`. The infimum is `sInf` of the image of $F$. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing with weighted diminishing steps `c / √(k+1) · w_j`, `2 c ∑_j w_j ‖g_j‖² ≤ μ`: for every `n ≥ 1`, `0 ≤ Φ(x*) − ψ(λⁿ) ≤ ‖λ⁰ − λ*‖_w² / (2 c √n)`, where `ψ(λ) = inf_F (Φ + λ·G) − λ·B` is the dual function and `(λ*, x*)` a market equilibrium (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_diminishing_scale_duality_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (c : ℝ) (hc : 0 < c) (hcC : 2 * c * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    ∀ n : ℕ, 0 < n →
      0 ≤ Φ xstar - ψ (lam n) ∧
      Φ xstar - ψ (lam n) ≤ (∑ j, (lam 0 j - ls j) ^ 2 / w j) / (2 * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
