-- Prove2me | Theorems.hex_5e.hex_90.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_moving_corridor_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_moving_corridor_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:14:28.622489+00:00
-- url     : https://prove2.me/theorems/5e9019c0-7a62-5c42-815e-45a141802cc2
-- title:
--   Corridor pricing with a phased-in corridor: if lo_k → lo and hi_k → hi, then λ_k → λ*
-- statement:
--   **Trial-and-error pricing with a phased-in price corridor: if the period-$k$ corridor bounds converge to their target values, the prices converge to the corridor equilibrium of the target corridor.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Fix a target corridor $[\ell_j,h_j]$ with $0\le\ell_j$, and let $\lambda^*$ be a corridor equilibrium for it, with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The corridor actually applied in period $k$ is $[\ell_{k,j},h_{k,j}]$ with $0\le\ell_{k,j}\le h_{k,j}$; it may change over time, for example when a floor and ceiling are phased in gradually. Starting from $\lambda^0\ge0$, the regulator runs
--   $$\lambda^{k+1}_j=\min\Bigl\{h_{k,j},\ \max\bigl\{\ell_{k,j},\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\kappa>0$, $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. the corridor bounds converge to the target: $\ell_{k,j}\to\ell_j$ and $h_{k,j}\to h_j$ as $k\to\infty$, for every $j$.
--
--   Then
--   $$\|\lambda^k-\lambda^*\|_w\to0\qquad\text{and}\qquad\lambda^k_j\to\lambda^*_j\ \text{for every }j .$$
--
--   No rate is required for the convergence of the corridor bounds: the corridor may approach its target arbitrarily slowly, and the prices still settle at the equilibrium of the target corridor. In the model, a corridor can therefore be phased in gradually without changing the long-run prices.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares; convergence of the bounds is `Filter.Tendsto` in the product topology on $\mathbb R^J$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor pricing with period-k bounds [lo_k, hi_k] (0 ≤ lo_k ≤ hi_k), under the hypotheses of the moving-corridor bound with κ > 0: if lo_k → lo and hi_k → hi, then ‖λ_k − λ*‖_w → 0 and λ_k → λ*, where λ* is a corridor equilibrium of the target corridor [lo, hi]. -/
theorem section_7_price_corridor_separate_steps_moving_corridor_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lok hik : ℕ → J → ℝ) (hlok : ∀ k j, 0 ≤ lok k j) (hlohik : ∀ k j, lok k j ≤ hik k j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hik k j) (max (lok k j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (hlolim : Filter.Tendsto lok Filter.atTop (nhds lo))
    (hhilim : Filter.Tendsto hik Filter.atTop (nhds hi)) :
    Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds ls) := by sorry

end CarbonPricingTraffic
