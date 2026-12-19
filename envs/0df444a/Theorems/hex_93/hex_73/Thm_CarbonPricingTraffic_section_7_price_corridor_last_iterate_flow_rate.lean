-- Prove2me | Theorems.hex_93.hex_73.Thm_CarbonPricingTraffic_section_7_price_corridor_last_iterate_flow_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_last_iterate_flow_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:17:22.32855+00:00
-- url     : https://prove2.me/theorems/93736731-7d83-56f6-b4fb-bccde5025181
-- title:
--   Corridor pricing: last-iterate flow convergence rate
-- statement:
--   This result gives a last-iterate convergence rate for the equilibrium flows under trial-and-error pricing inside a price corridor. No strong response condition is needed.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Run the clamped update with a constant step $\alpha>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   If $\alpha C\le\mu$, then for every $n\ge0$,
--   $$(n+1)\,\Bigl(\alpha\mu\,\|x(\lambda^n)-x^*\|^2\Bigr)^2\ \le\ 24\,\|\lambda^0-\lambda^*\|^4 .$$
--
--   The flows of the current round therefore converge to the corridor-equilibrium flow at rate $O(n^{-1/4})$ in norm. This holds for the last round itself, and without the response modulus $\kappa$ of the linear-rate results.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares; $\|\lambda^0-\lambda^*\|^4$ is the square of $\sum_j(\lambda^0_j-\lambda^*_j)^2$. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For `α C ≤ μ` and a corridor equilibrium `(λ*, x*)`, the flows of round `n` satisfy `(n + 1) (αμ ‖x(λⁿ) - x*‖²)² ≤ 24 ‖λ⁰ - λ*‖⁴`. -/
theorem section_7_price_corridor_last_iterate_flow_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n : ℕ, ((n : ℝ) + 1) * (α * μ * ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ^ 2 ≤
      24 * (∑ j, (lam 0 j - ls j) ^ 2) ^ 2 := by sorry

end CarbonPricingTraffic
