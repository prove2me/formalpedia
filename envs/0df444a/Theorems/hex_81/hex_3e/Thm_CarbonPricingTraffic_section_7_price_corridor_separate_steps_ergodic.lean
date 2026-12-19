-- Prove2me | Theorems.hex_81.hex_3e.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_ergodic
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_ergodic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:43:38.598318+00:00
-- url     : https://prove2.me/theorems/813e8e14-0b8d-5621-aa1d-a0d85fc3f61f
-- title:
--   Ergodic rate for corridor pricing with per-pollutant steps
-- statement:
--   This result gives an explicit $O(1/n)$ rate for the time-averaged traffic flow under trial-and-error pricing with price floors and ceilings, where each pollutant's price moves with its own step size.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Fix per-pollutant steps $\alpha_j>0$ with $C_\alpha=\sum_j\alpha_j\|g_j\|^2\le2\mu$, and put $c=2\mu-C_\alpha$. Start from any $\lambda^0\ge0$ and run the clamped update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   For $n\ge1$, let $\bar x^n=\frac1n\sum_{k<n}x(\lambda^k)$ and $D_0=\sum_j(\lambda^0_j-\lambda^*_j)^2/\alpha_j$. Then
--   $$n\,c\,\|\bar x^n-x^*\|^2\ \le\ D_0,$$
--   and for every pollutant $j$,
--   $$n\,c\,\bigl(G_j(\bar x^n)-G_j(x^*)\bigr)^2\ \le\ \|g_j\|^2\,D_0 .$$
--
--   **Formalization Note.** The averaged flow is the pointwise average of the equilibrium flows. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Clamped trial-and-error pricing with per-pollutant steps `α_j`, `Σ α_j‖g_j‖² ≤ 2μ`: the averaged flow satisfies `n c ‖x̄ₙ − x*‖² ≤ Σ (λ₀_j − λ*_j)²/α_j` with `c = 2μ − Σ α_j‖g_j‖²`, and likewise every emission level. -/
theorem section_7_price_corridor_separate_steps_ergodic (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : J → ℝ) (hα : ∀ j, 0 < α j)
    (hαC : ∑ j, α j * ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (n : ℕ) (hn : 0 < n) :
    let c := 2 * μ - ∑ j, α j * ∑ ip, g j ip ^ 2
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
    (n : ℝ) * c * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 / α j ∧
    ∀ j, (n : ℝ) * c *
      (Inst.totalExt (Inst.constExt g) j xbar - Inst.totalExt (Inst.constExt g) j xstar) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 / α j := by sorry

end CarbonPricingTraffic
