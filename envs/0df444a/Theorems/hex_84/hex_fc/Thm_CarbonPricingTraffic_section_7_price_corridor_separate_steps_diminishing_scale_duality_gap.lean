-- Prove2me | Theorems.hex_84.hex_fc.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_diminishing_scale_duality_gap
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_diminishing_scale_duality_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:22:53.616001+00:00
-- url     : https://prove2.me/theorems/84fcc981-f824-51c8-992d-3d69a47d5521
-- title:
--   Price corridor with weighted diminishing steps $c\,w_j/\sqrt{k+1}$: duality gap $O(1/\sqrt n)$
-- statement:
--   This result gives an explicit, horizon-free rate for corridor-clamped trial-and-error pricing (Section 7) with pollutant-specific step weights $w_j$ and the diminishing scale $\alpha_k=c/\sqrt{k+1}$. The dual values of the prices approach their maximum over the corridor at rate $O(1/\sqrt n)$.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), and let $\Phi$ be a convex potential of $\tau$. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$. The dual function is
--   $$\psi(\lambda)=\inf_{y\in F}\Bigl(\Phi(y)+\sum_j\lambda_jG_j(y)\Bigr)-\sum_j\lambda_jB_j ,\qquad \lambda\in\mathbb R^J .$$
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Let $c>0$ with $2cC_w\le\mu$, and run the corridor-clamped update with steps $\alpha_kw_j$ from any $\lambda^0$ in the corridor,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\Bigl\{\underline\lambda_j,\ \lambda^k_j+\frac{c\,w_j}{\sqrt{k+1}}\bigl(G_j(x(\lambda^k))-B_j\bigr)\Bigr\}\Bigr\}.$$
--   Then for every $n\ge1$,
--   $$0\ \le\ \psi(\lambda^*)-\psi(\lambda^n)\ \le\ \frac{\|\lambda^0-\lambda^*\|_w^2}{2c\sqrt n}.$$
--
--   A corridor equilibrium price maximizes $\psi$ over the corridor, so the prices are $O(1/\sqrt n)$-optimal for the corridor-restricted dual problem at every round, without knowing the horizon. With $w\equiv1$ this is the corridor duality-gap rate for a common step.
--
--   **Formalization Note.** Norms are written as (weighted) sums of squares. The step for pollutant $j$ is `c / Real.sqrt ((k : ℝ) + 1) * w j`. Emissions are `Inst.totalExt (Inst.constExt g) j`. The infimum is `sInf` of the image of $F$. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Corridor-clamped trial-and-error pricing with weighted diminishing steps `c / √(k+1) · w_j`, `2 c ∑_j w_j ‖g_j‖² ≤ μ`, started in the corridor: for every `n ≥ 1`, `0 ≤ ψ(λ*) − ψ(λⁿ) ≤ ‖λ⁰ − λ*‖_w² / (2 c √n)`, where `ψ(λ) = inf_F (Φ + λ·G) − λ·B` is the dual function and `(λ*, x*)` a corridor equilibrium (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 7, p. 40). -/
theorem section_7_price_corridor_separate_steps_diminishing_scale_duality_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (c : ℝ) (hc : 0 < c) (hcC : 2 * c * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    ∀ n : ℕ, 0 < n →
      0 ≤ ψ ls - ψ (lam n) ∧
      ψ ls - ψ (lam n) ≤ (∑ j, (lam 0 j - ls j) ^ 2 / w j) / (2 * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
