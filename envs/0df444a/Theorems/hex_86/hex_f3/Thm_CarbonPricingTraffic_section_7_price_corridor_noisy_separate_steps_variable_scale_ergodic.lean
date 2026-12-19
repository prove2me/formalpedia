-- Prove2me | Theorems.hex_86.hex_f3.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_variable_scale_ergodic
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_variable_scale_ergodic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:29:30.073513+00:00
-- url     : https://prove2.me/theorems/86f33827-a03d-564f-8743-df0743c6d8cc
-- title:
--   Price corridor, noisy pricing with separate step weights and variable scale: rate for the scale-weighted average flow
-- statement:
--   This result gives an explicit rate for the step-weighted average flow of corridor-clamped trial-and-error pricing (Section 7) when emissions are measured with errors and each credit market uses its own step weight $w_j>0$ times a variable common scale $\eta_k$.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   In round $k$ the regulator observes $o^k\in\mathbb R^J$ instead of $G(x(\lambda^k))$. Write $\nu_k=\bigl(\sum_jw_j(o^k_j-G_j(x(\lambda^k)))^2\bigr)^{1/2}$. Start from $\lambda^0\ge0$, choose scales $\eta_k>0$ with $\eta_kC_w\le\mu$, and update
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\bigl\{\underline\lambda_j,\ \lambda^k_j+\eta_kw_j(o^k_j-B_j)\bigr\}\Bigr\}.$$
--   Assume that $\sum_{k<n}\eta_k\nu_k\le S$ for all $n$. For $n\ge1$ put $A_n=\sum_{k<n}\eta_k$, and let
--   $$\bar x^n=\frac1{A_n}\sum_{k<n}\eta_k\,x(\lambda^k)$$
--   be the scale-weighted average flow. Then
--   $$A_n\,\mu\,\|\bar x^n-x^*\|^2\ \le\ \bigl(\|\lambda^0-\lambda^*\|_w+S\bigr)^2+2S^2 .$$
--
--   So $\|\bar x^n-x^*\|^2=O(1/A_n)$, and the average flow converges to $x^*$ whenever $\sum_k\eta_k=\infty$. The errors $\nu_k$ themselves need not be bounded. Without errors ($S=0$) the bound reduces to the noiseless weighted estimate $\|\lambda^0-\lambda^*\|_w^2$, and with $w\equiv1$ it is the unweighted noisy variable-step corridor bound.
--
--   **Formalization Note.** The scale is the Lean variable `α`, and the step for pollutant $j$ in round $k$ is `α k * w j`. The weighted average is taken coordinatewise; flow norms are Euclidean. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor-clamped trial-and-error pricing with step weights `w_j > 0`, a variable scale `α_k > 0` with `α_k ∑_j w_j ‖g_j‖² ≤ μ`, and noisy observations `obs` with `∑_{k<n} α_k ν_k ≤ S`, `ν_k = (∑_j w_j (obs_kj − G_j(x(λᵏ)))²)^{1/2}`: the scale-weighted average flow `x̄ⁿ = Aₙ⁻¹ ∑_{k<n} α_k x(λᵏ)` satisfies `Aₙ μ ‖x̄ⁿ − x*‖² ≤ (‖λ⁰ − λ*‖_w + S)² + 2 S²`, `Aₙ = ∑_{k<n} α_k`, `‖v‖_w² = ∑_j v_j² / w_j`, at a corridor equilibrium (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_noisy_separate_steps_variable_scale_ergodic (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * w j * (obs k j - B j))))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S)
    (n : ℕ) (hn : 0 < n) :
    let A := ∑ k ∈ Finset.range n, α k
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A
    A * μ * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤
      (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) ^ 2 + 2 * S ^ 2 := by sorry

end CarbonPricingTraffic
