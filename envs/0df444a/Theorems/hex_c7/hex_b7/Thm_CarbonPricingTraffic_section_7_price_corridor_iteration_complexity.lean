-- Prove2me | Theorems.hex_c7.hex_b7.Thm_CarbonPricingTraffic_section_7_price_corridor_iteration_complexity
-- name    : CarbonPricingTraffic.section_7_price_corridor_iteration_complexity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:50:22.914004+00:00
-- url     : https://prove2.me/theorems/c7b7ba19-a23f-53a8-a3d3-782ecb2b211f
-- title:
--   Corridor pricing: exponential decay and iteration count
-- statement:
--   This result gives an exponential decay bound and an explicit iteration count for trial-and-error pricing inside a price corridor when aggregate emissions respond strongly enough to prices. Price corridors are the price floors and ceilings of an emission trading system such as ETS-II.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Assume the emission response is strongly monotone in prices with modulus $\kappa$: for every $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\ \le\ -\kappa\,\|\lambda-\lambda^*\|^2 .$$
--   Run the clamped update with a constant step $\alpha>0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\},$$
--   where $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$. Let $D_n=\|\lambda^n-\lambda^*\|^2$. Then:
--
--   1. for every $n$,
--   $$D_n\le e^{-\alpha\kappa n}\,D_0;$$
--   2. for every accuracy $\varepsilon>0$ and every $n$ with $\alpha\kappa\,n\ge\log(D_0/\varepsilon)$, we have $D_n\le\varepsilon$.
--
--   Hence $O\bigl(\tfrac1{\alpha\kappa}\log\tfrac{D_0}{\varepsilon}\bigr)$ rounds of corridor price adjustment suffice to reach squared accuracy $\varepsilon$.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The initial price $\lambda^0\ge0$ need not lie in the corridor. Lean's `Real.log` is $0$ at $0$; part 2 still holds when $D_0=0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Iteration complexity of corridor-clamped trial-and-error pricing: under the hypotheses of the corridor linear rate, `‖λ_n − λ*‖² ≤ exp(−α κ n) ‖λ_0 − λ*‖²`, and `‖λ_n − λ*‖² ≤ ε` as soon as `α κ n ≥ log(‖λ_0 − λ*‖² / ε)`. -/
theorem section_7_price_corridor_iteration_complexity (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    (∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤ Real.exp (-(α * κ * n)) * ∑ j, (lam 0 j - ls j) ^ 2) ∧
    (∀ ε > 0, ∀ n : ℕ, Real.log ((∑ j, (lam 0 j - ls j) ^ 2) / ε) ≤ α * κ * n →
      ∑ j, (lam n j - ls j) ^ 2 ≤ ε) := by sorry

end CarbonPricingTraffic
