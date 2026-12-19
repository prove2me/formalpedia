-- Prove2me | Theorems.hex_9a.hex_ce.Thm_CarbonPricingTraffic_section_7_multi_pollutant_separate_steps_stopping_rule
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_separate_steps_stopping_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:01:22.275286+00:00
-- url     : https://prove2.me/theorems/9acee8f3-7435-5195-9ad5-d3915a8b57eb
-- title:
--   Pricing with separate step sizes: a correct and terminating stopping rule
-- statement:
--   **Pricing with separate step sizes: a correct and terminating stopping rule.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_pg_{j,p}x_p$ and caps are $B_j$. Pollutant $j$ has its own step size $\alpha w_j$, with $w_j>0$. Write
--   $$\|\lambda\|_{w^{-1}}=\Bigl(\sum_j\lambda_j^2/w_j\Bigr)^{1/2},\qquad C_w=\sum_jw_j\|g_j\|^2 .$$
--   For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$: $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Run the trial-and-error update
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha w_j(G_j(x(\lambda^k))-B_j)\}$$
--   from $\lambda^0\ge0$. Assume:
--
--   1. $\kappa>0$ and, for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_{w^{-1}}^2$;
--   2. $\alpha>0$, $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}\in[0,1)$ and fix a tolerance $\varepsilon>0$. Then:
--
--   1. **(correctness)** whenever $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le(1-q)\varepsilon$, we have $\|\lambda^n-\lambda^*\|_{w^{-1}}\le\varepsilon$;
--   2. **(termination)** some $n$ satisfies $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le(1-q)\varepsilon$.
--
--   So with per-pollutant step sizes, "stop at the first $n$ whose weighted price update is at most $(1-q)\varepsilon$" is a correct and terminating stopping rule that uses only observed prices.
--
--   **Formalization Note** Norms are written as square roots of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Stopping rule for multi-pollutant pricing with separate step sizes `α w_j`: in the weighted norm `‖v‖ = √(∑ v_j²/w_j)`, with `κ > 0` and `q = √(1 − α κ)`, for every `ε > 0`, (1) `‖λ_n − λ_{n+1}‖ ≤ (1 − q) ε` implies `‖λ_n − λ*‖ ≤ ε`, and (2) some `n` satisfies `‖λ_n − λ_{n+1}‖ ≤ (1 − q) ε`. -/
theorem section_7_multi_pollutant_separate_steps_stopping_rule (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ ε > 0,
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ (1 - Real.sqrt (1 - α * κ)) * ε →
        Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ ε) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤
        (1 - Real.sqrt (1 - α * κ)) * ε) := by sorry

end CarbonPricingTraffic
