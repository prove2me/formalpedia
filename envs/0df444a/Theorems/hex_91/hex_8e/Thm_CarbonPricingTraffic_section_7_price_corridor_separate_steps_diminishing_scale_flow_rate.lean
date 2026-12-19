-- Prove2me | Theorems.hex_91.hex_8e.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_diminishing_scale_flow_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_diminishing_scale_flow_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:38:54.249471+00:00
-- url     : https://prove2.me/theorems/918e8686-1648-5771-b8a4-d5ff7a69f5d3
-- title:
--   Price corridor, weighted steps with diminishing scale: best-iterate flow within $O(1/\sqrt n)$
-- statement:
--   This result gives an explicit, horizon-free best-iterate rate for the equilibrium flows of corridor-clamped trial-and-error pricing (Section 7) with pollutant-specific step weights $w_j$ and the diminishing step scale $c/\sqrt{k+1}$. Among the first $n$ rounds, some equilibrium flow is within squared distance $O(1/\sqrt n)$ of the corridor equilibrium flow.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_{w^{-1}}^2=\sum_jv_j^2/w_j$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Let $c>0$ with $cC_w\le\mu$, and run the corridor-clamped update with steps $c\,w_j/\sqrt{k+1}$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\Bigl\{\underline\lambda_j,\ \lambda^k_j+\frac{c\,w_j}{\sqrt{k+1}}\bigl(G_j(x(\lambda^k))-B_j\bigr)\Bigr\}\Bigr\}.$$
--   Then for every $n\ge1$ there is a round $k<n$ with
--   $$\|x(\lambda^k)-x^*\|^2\ \le\ \frac{\|\lambda^0-\lambda^*\|_{w^{-1}}^2}{\mu c\sqrt n}.$$
--
--   The weights let the regulator adjust pollutants with very different emission scales at different speeds, and the diminishing scale makes the guarantee hold at every round without knowing the horizon. With $w\equiv1$ this is the best-iterate part of the unweighted diminishing-step flow rate.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The step is written `c / Real.sqrt ((k : ℝ) + 1) * w j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor-clamped trial-and-error pricing with steps `c w_j / √(k+1)`, `c C_w ≤ μ`: for every `n ≥ 1` some round `k < n` satisfies `‖x(λᵏ) − x*‖² ≤ ‖λ⁰ − λ*‖²_{w⁻¹} / (μ c √n)` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_separate_steps_diminishing_scale_flow_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n : ℕ, 0 < n →
      ∃ k < n, ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
        (∑ j, (lam 0 j - ls j) ^ 2 / w j) / (μ * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
