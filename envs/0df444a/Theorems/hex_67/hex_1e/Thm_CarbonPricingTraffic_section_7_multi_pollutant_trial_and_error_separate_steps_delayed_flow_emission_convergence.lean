-- Prove2me | Theorems.hex_67.hex_1e.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_delayed_flow_emission_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_delayed_flow_emission_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:06:12.667227+00:00
-- url     : https://prove2.me/theorems/671e5d07-8684-5b0c-8673-8185a0aa7b33
-- title:
--   Delayed multi-pollutant pricing: flows converge at the price rate, μ‖x(λ_n) − x*‖ ≤ √C_w ρ^n ‖λ_0 − λ*‖_w, and emissions converge
-- statement:
--   **Under delayed multi-pollutant pricing, traffic flows converge to the equilibrium flow at the same linear rate as the prices, and emissions converge to their equilibrium values.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator learns emissions with a delay of $d\ge0$ periods, so it updates with the emissions observed $d$ periods earlier. Starting from $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^{k-d}))-B_j\bigr)\bigr\},\qquad\alpha>0 ,$$
--   with the convention $\lambda^{i}=\lambda^0$ for $i<0$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and $\beta=\alpha C_w/\mu$. Then:
--
--   1. for every $\rho\in(0,1]$ with $(q+\beta)\rho^d+\beta\le\rho^{d+1}$ and every $n$,
--   $$\mu\,\|x(\lambda^n)-x^*\|\le\sqrt{C_w}\,\rho^n\,\|\lambda^0-\lambda^*\|_w ,$$
--   where $\|\cdot\|$ is the Euclidean norm on path flows;
--   2. if $q+2\beta<1$, then:
--      1. the flows converge, $\sum_{i,p}(x(\lambda^n)_{i,p}-x^*_{i,p})^2\to0$;
--      2. the emissions converge, $G_j(x(\lambda^n))\to G_j(x^*)$ for every $j$;
--      3. for every $\varepsilon>0$, eventually $G_j(x(\lambda^n))\le B_j+\varepsilon$ for all $j$.
--
--   The regulator and the road users care about flows and emissions rather than prices. With delayed measurements, flows inherit the linear rate of the prices through the Lipschitz dependence of strongly monotone equilibria on the price, and the cap is eventually met up to any tolerance.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. The delayed index is the natural-number subtraction `k - d`, so the first $d+1$ updates use the emissions at $\lambda^0$. The quantities $q$ and $\beta$ are passed as parameters together with their defining equations.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the d-period delayed pricing theorem: for every admissible ρ, μ ‖x(λ_n) − x*‖ ≤ √C_w ρ^n ‖λ_0 − λ*‖_w; if q + 2β < 1, the flows and the emissions G_j(x(λ_n)) converge to their equilibrium values and eventually G_j(x(λ_n)) ≤ B_j + ε for all j. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_delayed_flow_emission_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (d : ℕ)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam (k - d))) - B j)))
    (q β : ℝ) (hq : q = Real.sqrt (1 - α * κ))
    (hβ : β = α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) :
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1) →
      ∀ n, μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤ Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * (ρ ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j))) ∧
    (q + 2 * β < 1 →
      Filter.Tendsto (fun n => ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) ∧
      (∀ j, Filter.Tendsto (fun n => Inst.totalExt (Inst.constExt g) j (xs (lam n)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam n)) ≤ B j + ε) := by sorry

end CarbonPricingTraffic
