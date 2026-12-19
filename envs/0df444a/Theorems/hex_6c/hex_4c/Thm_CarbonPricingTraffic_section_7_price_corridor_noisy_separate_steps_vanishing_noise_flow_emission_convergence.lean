-- Prove2me | Theorems.hex_6c.hex_4c.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_vanishing_noise_flow_emission_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_vanishing_noise_flow_emission_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:29:03.869895+00:00
-- url     : https://prove2.me/theorems/6c4c3655-da12-5352-9151-8b79ba4a59fc
-- title:
--   Vanishing measurement errors: flows, emissions and measurements of noisy corridor pricing converge to their equilibrium values
-- statement:
--   **Under the strong-monotonicity hypotheses of the linear rate and vanishing (not necessarily summable) measurement errors, noisy corridor pricing drives flows, emissions and measurements to their equilibrium values.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Each price is confined to a corridor $[\ell_j,h_j]$ with $0\le\ell_j$. Let $\lambda^*$ be a corridor equilibrium with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   Starting from $\lambda^0\ge0$, the regulator observes noisy emissions $o^k$ and updates
--   $$\lambda^{k+1}_j=\min\bigl\{h_j,\ \max\{\ell_j,\ \lambda^k_j+\alpha w_j(o^k_j-B_j)\}\bigr\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm, with $\kappa>0$: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. the weighted observation errors vanish asymptotically:
--   $$\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}\longrightarrow0\qquad(k\to\infty).$$
--
--   Then:
--
--   1. the prices converge, $\lambda^n\to\lambda^*$;
--   2. the flows converge, $\sum_{i,p}(x(\lambda^n)_{i,p}-x^*_{i,p})^2\to0$;
--   3. the true emissions and the measurements converge to the equilibrium emissions, $G_j(x(\lambda^n))\to G_j(x^*)$ and $o^n_j\to G_j(x^*)$;
--   4. if $\lambda^*_j<h_j$, then for every $\varepsilon>0$, eventually $G_j(x(\lambda^n))\le B_j+\varepsilon$ and $o^n_j\le B_j+\varepsilon$;
--   5. if $\lambda^*_j>\ell_j$, then for every $\varepsilon>0$, eventually $G_j(x(\lambda^n))\ge B_j-\varepsilon$ and $o^n_j\ge B_j-\varepsilon$.
--
--   This complements the price convergence under vanishing errors with the quantities a regulator actually observes: traffic flows, true emissions and measured emissions all settle at their equilibrium values, and the cap is eventually met up to any tolerance.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted noisy corridor linear rate with κ > 0 and weighted observation errors tending to 0 (not necessarily summable): λ_n → λ*, ‖x(λ_n) − x*‖² → 0, G_j(x(λ_n)) → G_j(x*), obs_nj → G_j(x*), with eventual one-sided bounds at B_j according to whether λ*_j is below its ceiling or above its floor. -/
theorem section_7_price_corridor_noisy_separate_steps_vanishing_noise_flow_emission_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (hnoise : Filter.Tendsto (fun k =>
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto lam Filter.atTop (nhds ls) ∧
      Filter.Tendsto (fun n => ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) ∧
      (∀ j, Filter.Tendsto (fun n => Inst.totalExt (Inst.constExt g) j (xs (lam n)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
      (∀ j, Filter.Tendsto (fun n => obs n j) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
      (∀ j, ls j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam n)) ≤ B j + ε ∧ obs n j ≤ B j + ε) ∧
      (∀ j, lo j < ls j → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        B j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam n)) ∧ B j - ε ≤ obs n j) := by sorry

end CarbonPricingTraffic
