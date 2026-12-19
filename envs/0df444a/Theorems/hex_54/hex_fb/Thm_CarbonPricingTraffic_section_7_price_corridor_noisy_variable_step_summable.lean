-- Prove2me | Theorems.hex_54.hex_fb.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_variable_step_summable
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_variable_step_summable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:46:50.700692+00:00
-- url     : https://prove2.me/theorems/54fbfd9f-6fc6-54f1-9896-be76f48bc216
-- title:
--   Noisy variable-step corridor pricing: summability of the step-weighted flow error
-- statement:
--   This result shows that trial-and-error pricing inside a price corridor, run with noisy emission measurements and variable step sizes, makes the step-weighted squared flow error summable whenever the step-weighted observation errors are summable. Price corridors are the price floors and ceilings of an emission trading system such as ETS-II.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   In round $k$ the regulator observes $o^k\in\mathbb R^J$ instead of $G(x(\lambda^k))$. Write $\nu_k=\|o^k-G(x(\lambda^k))\|$. Start from $\lambda^0\ge0$, choose steps $\alpha_k>0$ with $\alpha_kC\le\mu$, and update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_k(o^k_j-B_j)\bigr\}\Bigr\}.$$
--   Assume that $\sum_{k<n}\alpha_k\nu_k\le S$ for every $n$. Then, for every $n$,
--   $$\mu\sum_{k<n}\alpha_k\,\|x(\lambda^k)-x^*\|^2\ \le\ \bigl(\|\lambda^0-\lambda^*\|+S\bigr)^2+2S^2 .$$
--
--   So $\sum_k\alpha_k\|x(\lambda^k)-x^*\|^2<\infty$. If moreover $\sum_k\alpha_k=\infty$, the flow error becomes arbitrarily small along a subsequence.
--
--   **Formalization Note.** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy corridor-clamped pricing with variable steps `α_k C ≤ μ`: if `Σ_{k<n} α_k ν_k ≤ S` for all `n`, then `μ Σ_{k<n} α_k ‖x(λ_k) − x*‖² ≤ (‖λ₀ − λ*‖ + S)² + 2S²` for any corridor equilibrium `(λ*, x*)`. -/
theorem section_7_price_corridor_noisy_variable_step_summable (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j))))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n, μ * ∑ k ∈ Finset.range n, α k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
      (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2 := by sorry

end CarbonPricingTraffic
