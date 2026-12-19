-- Prove2me | Theorems.hex_bf.hex_49.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_variable_scale_ergodic
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_variable_scale_ergodic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:39:43.132982+00:00
-- url     : https://prove2.me/theorems/bf496e27-4cc7-5f86-933f-42450a817036
-- title:
--   Ergodic flow rate for corridor pricing with pollutant-specific variable steps
-- statement:
--   **Ergodic flow rate for corridor trial-and-error pricing with pollutant-specific, time-varying step sizes.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$. Fix weights $w_j>0$ and write $C_w=\sum_jw_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Start from any $\lambda^0\ge0$, choose base steps $\alpha_k>0$ with $\alpha_kC_w\le\mu$, and run the clamped update with pollutant-specific steps $\alpha_kw_j$:
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_kw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   For $n\ge1$, put $A_n=\sum_{k<n}\alpha_k$ and let
--   $$\bar x^n=\frac1{A_n}\sum_{k<n}\alpha_k\,x(\lambda^k)$$
--   be the step-weighted average flow. Then
--   $$A_n\,\mu\,\|\bar x^n-x^*\|^2\ \le\ \sum_j\frac{(\lambda^0_j-\lambda^*_j)^2}{w_j} .$$
--
--   In particular, $\bar x^n\to x^*$ whenever $\sum_k\alpha_k=\infty$, at rate $O(1/A_n)$. The initial price error is measured in the weighted norm matched to the step sizes. With $w\equiv1$ this is the common-step corridor ergodic bound.
--
--   **Formalization Note.** The weighted average is taken coordinatewise. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Step-weighted average flows of corridor trial-and-error pricing with steps α_k w_j satisfy A_n μ ‖x̄ⁿ − x*‖² ≤ Σ_j (λ⁰_j − λ*_j)² / w_j. -/
theorem section_7_price_corridor_separate_steps_variable_scale_ergodic (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j)
        (lam k j + α k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (n : ℕ) (hn : 0 < n) :
    let A := ∑ k ∈ Finset.range n, α k
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A
    A * μ * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 / w j := by sorry

end CarbonPricingTraffic
