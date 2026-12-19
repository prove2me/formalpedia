-- Prove2me | Theorems.hex_8e.hex_63.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_diminishing_scale_average_flow_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_diminishing_scale_average_flow_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:33:01.495718+00:00
-- url     : https://prove2.me/theorems/8e63b9f2-c3f0-5a93-a6f9-a09f07d7d5b5
-- title:
--   Price corridor, noisy measurements, weighted diminishing steps: average flow within $O(1/\sqrt n)$
-- statement:
--   This result gives an explicit, horizon-free rate for the scale-weighted average of the equilibrium flows of corridor-clamped trial-and-error pricing (Section 7) with pollutant-specific step weights $w_j$ and the diminishing step scale $c/\sqrt{k+1}$, when the regulator only observes noisy emission measurements whose step-weighted errors have bounded total $S$. The average of the first $n$ equilibrium flows is within squared distance $O(1/\sqrt n)$ of the corridor equilibrium flow.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_{w^{-1}}^2=\sum_jv_j^2/w_j$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Let $c>0$ with $cC_w\le\mu$. In round $k$ the regulator observes an emission vector $o^k\in\mathbb R^J$ (a noisy measurement of $G(x(\lambda^k))$) and runs the corridor-clamped update with steps $c\,w_j/\sqrt{k+1}$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\Bigl\{\underline\lambda_j,\ \lambda^k_j+\frac{c\,w_j}{\sqrt{k+1}}\bigl(o^k_j-B_j\bigr)\Bigr\}\Bigr\}.$$
--   Assume the weighted measurement errors $\nu_k=\bigl(\sum_jw_j(o^k_j-G_j(x(\lambda^k)))^2\bigr)^{1/2}$ satisfy, for every $n$,
--   $$\sum_{k=0}^{n-1}\frac{c}{\sqrt{k+1}}\,\nu_k\ \le\ S .$$
--   For $n\ge1$ let $A_n=\sum_{k=0}^{n-1}\frac{c}{\sqrt{k+1}}$ and let $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\frac{c}{\sqrt{k+1}}\,x(\lambda^k)$ be the scale-weighted average flow. Then
--   $$\|\bar x^n-x^*\|^2\ \le\ \frac{\bigl(\|\lambda^0-\lambda^*\|_{w^{-1}}+S\bigr)^2+2S^2}{\mu c\sqrt n}.$$
--
--   The weights let the regulator adjust pollutants with very different emission scales at different speeds, and the diminishing scale makes the guarantee hold at every round without knowing the horizon. With exact measurements ($S=0$) the bound becomes $\|\lambda^0-\lambda^*\|_{w^{-1}}^2/(\mu c\sqrt n)$, and with $w\equiv1$ it is the average-flow part of the corridor noisy diminishing-step flow rate.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares (and `Real.sqrt` of weighted sums of squares for the price distance and the noise). The observations are an arbitrary sequence `obs`. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`. The step is written `c / Real.sqrt ((k : ℝ) + 1) * w j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor-clamped trial-and-error pricing from noisy observations `obs` with steps `c / √(k+1) · w_j`, `c ∑_j w_j ‖g_j‖² ≤ μ`, and weighted observation errors `∑_{k<n} c/√(k+1) · ν_k ≤ S`, `ν_k = (∑_j w_j (obs_kj − G_j(x(λᵏ)))²)^{1/2}`: for every `n ≥ 1` the scale-weighted average flow `x̄ⁿ` satisfies `‖x̄ⁿ − x*‖² ≤ ((‖λ⁰ − λ*‖_w + S)² + 2 S²) / (μ c √n)` with `‖v‖_w² = ∑_j v_j² / w_j`, at a corridor equilibrium (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_noisy_separate_steps_diminishing_scale_average_flow_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (c : ℝ) (hc : 0 < c) (hcC : c * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j * (obs k j - B j))))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      ∑ ip, (xbar ip - xstar ip) ^ 2 ≤
        ((Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) ^ 2 + 2 * S ^ 2) /
          (μ * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
