-- Prove2me | Theorems.hex_78.hex_bc.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_last_iterate_residual_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_last_iterate_residual_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:07:29.080711+00:00
-- url     : https://prove2.me/theorems/78bcd83c-261b-5363-a823-6fddc6df5fa2
-- title:
--   Weighted corridor pricing: last-iterate $O(1/n)$ rate of price changes
-- statement:
--   This result gives a last-iterate $O(1/n)$ rate, in the weighted norm, for the price changes of trial-and-error pricing with pollutant-specific step weights inside a price corridor. No strong response condition is needed.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Fix weights $w_j>0$, measure prices in the weighted norm $\|\lambda\|_w^2=\sum_j\lambda_j^2/w_j$, and write $C_w=\sum_jw_j\|g_j\|^2$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Run the clamped update with a constant step $\alpha>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   If $\alpha C_w\le\mu$, then for every $n\ge0$,
--   $$(n+1)\,\|\lambda^{n+1}-\lambda^n\|_w^2\ \le\ 2\,\|\lambda^0-\lambda^*\|_w^2 .$$
--
--   The weighted price change $(\lambda^{n+1}_j-\lambda^n_j)/(\alpha w_j)$ is the projected excess emission of pollutant $j$, so the observed market imbalance in the last round decays like $1/\sqrt n$. The bound holds without the response modulus $\kappa$ of the linear-rate results. With all weights equal to $1$ it reduces to the unweighted last-iterate rate.
--
--   **Formalization Note.** Weighted norms are written as sums of squares divided by $w_j$. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For step weights `w`, `α C_w ≤ μ`, and a corridor equilibrium `λ*`, weighted corridor-clamped trial-and-error pricing satisfies `(n + 1) ‖λ^{n+1} - λⁿ‖²_w ≤ 2 ‖λ⁰ - λ*‖²_w` for every `n`. -/
theorem section_7_price_corridor_separate_steps_last_iterate_residual_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n : ℕ, ((n : ℝ) + 1) * ∑ j, (lam (n + 1) j - lam n j) ^ 2 / w j ≤
      2 * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by sorry

end CarbonPricingTraffic
