-- Prove2me | Theorems.hex_7c.hex_49.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_multi_period_delay
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_multi_period_delay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:00:48.238734+00:00
-- url     : https://prove2.me/theorems/7c499eb1-1216-5606-94b9-fd3f1be30dca
-- title:
--   Corridor pricing with a measurement delay of d periods converges linearly whenever q + 2β < 1
-- statement:
--   **Corridor trial-and-error pricing with a measurement delay of $d$ periods converges at a linear rate whenever $q+2\beta<1$, for every delay $d$.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Each price is confined to a corridor $[\ell_j,h_j]$ with $0\le\ell_j$. Let $\lambda^*$ be a corridor equilibrium with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator learns emissions with a delay of $d\ge0$ periods, so it updates with the emissions observed $d$ periods earlier. Starting from $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^{k-d}))-B_j\bigr)\bigr\}\Bigr\},\qquad\alpha>0 ,$$
--   with the convention $\lambda^{i}=\lambda^0$ for $i<0$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and $\beta=\alpha C_w/\mu$. Then:
--
--   1. for every $\rho\in(0,1]$ with $(q+\beta)\rho^d+\beta\le\rho^{d+1}$ and every $n$,
--   $$\|\lambda^n-\lambda^*\|_w\le\rho^n\,\|\lambda^0-\lambda^*\|_w ;$$
--   2. if $q+2\beta<1$, then such a $\rho$ exists with $\rho<1$, and $\|\lambda^n-\lambda^*\|_w\to0$.
--
--   The condition $q+2\beta<1$ does not depend on the delay, so every fixed delay is tolerated under it; the delay only slows the rate: when $\beta>0$, the smallest admissible $\rho$ tends to $1$ as $d$ grows. For $d=0$ the condition on $\rho$ reads $q+2\beta\le\rho$, and for $d=1$ it says that $\rho$ is at least the larger root of $\rho^2=(q+\beta)\rho+\beta$.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. The delayed index is the natural-number subtraction `k - d`, so the first $d+1$ updates use the emissions at $\lambda^0$. The quantities $q$ and $\beta$ are passed as parameters together with their defining equations.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor pricing λ_{k+1,j} = min(hi_j, max(lo_j, λ_kj + α w_j (G_j(x(λ_{k−d})) − B_j))) with delay d under the hypotheses of the weighted corridor linear rate, q = √(1 − α κ), β = α C_w / μ: for every ρ ∈ (0, 1] with (q + β) ρ^d + β ≤ ρ^(d+1), ‖λ_n − λ*‖_w ≤ ρ^n ‖λ_0 − λ*‖_w; if q + 2β < 1 such a ρ < 1 exists and ‖λ_n − λ*‖_w → 0. -/
theorem section_7_price_corridor_separate_steps_multi_period_delay (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (d : ℕ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam (k - d))) - B j))))
    (q β : ℝ) (hq : q = Real.sqrt (1 - α * κ))
    (hβ : β = α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) :
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1) →
      ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
        ρ ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j)) ∧
    (q + 2 * β < 1 → (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1)) ∧
      Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0)) := by sorry

end CarbonPricingTraffic
