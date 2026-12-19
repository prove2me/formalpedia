-- Prove2me | Theorems.hex_8a.hex_0a.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:00:23.821796+00:00
-- url     : https://prove2.me/theorems/8a0a2911-7d7e-55b6-bcf8-f6242137f658
-- title:
--   Rate of compliance for multi-pollutant trial-and-error pricing
-- statement:
--   This result gives an explicit rate for decentralized trial-and-error pricing in multi-pollutant credit markets.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). For each pollutant $j\in J$ let $g_j\in\mathbb R^P$ be constant emission factors with total emissions $G_j(x)=\sum_pg_{j,p}x_p$ and $B_j$ credits. For every price vector $l\ge0$ fix $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$, and run
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha\big(G_j(x(\lambda_k))-B_j\big)\Big)$$
--   from some $\lambda_0\ge0$. Let $(x^*,\lambda^*)$ be a market equilibrium (Section 5.3), and set
--   $$C=\sum_j\|g_j\|^2,\qquad c=\alpha(2\mu-\alpha C)>0,\qquad D_0=\|\lambda_0-\lambda^*\|^2.$$
--   Then for every $n\ge1$ there is a round $k<n$ with:
--
--   1. $c\,n\,\|x(\lambda_k)-x^*\|^2\le D_0$;
--   2. $c\,n\,\big(\max(0,G_j(x(\lambda_k))-B_j)\big)^2\le\|g_j\|^2D_0$ for every pollutant $j$.
--
--   So within $n$ rounds, the best round violates every budget by at most $\|g_j\|\sqrt{D_0/(cn)}=O(1/\sqrt n)$. The bound depends only on the step size, the strong-monotonicity constant, the emission factors and the distance of the initial prices from a market-clearing price vector.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes); Section 7 (Conclusion), p. 40 (robust pricing rules)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Rate of compliance for multi-pollutant trial-and-error credit pricing** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3,
pp. 33–34, market equilibria of tradable credit schemes; Section 7, p. 40, robust pricing rules).
In the setting of multi-pollutant trial-and-error pricing (`τ` `μ`-strongly monotone, constant
factors `g_j`, `xs l ∈ WE(τ + ∑_j l_j g_j)`, update
`λ_{k+1,j} = max(0, λ_{k,j} + α (G_j(x(λ_k)) − B_j))` from `λ₀ ≥ 0`), let `(x*, λ*)` be a market
equilibrium, `C = ∑_j ‖g_j‖²`, `α C < 2μ`, `c = α (2μ − α C)`, and `D₀ = ‖λ₀ − λ*‖²`. Then for every
`n ≥ 1` some round `k < n` satisfies
1. `c n ‖x(λ_k) − x*‖² ≤ D₀`;
2. `c n (max(0, G_j(x(λ_k)) − B_j))² ≤ ‖g_j‖² D₀` for every pollutant `j`,
so within `n` rounds the best round violates every budget by `O(1/√n)`. -/
theorem section_7_multi_pollutant_trial_and_error_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℝ) (hα : 0 < α)
    (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (n : ℕ) (hn : 0 < n) :
    ∃ k < n,
      α * (2 * μ - α * ∑ j, ∑ ip, g j ip ^ 2) * n * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
        ∑ j, (lam 0 j - ls j) ^ 2 ∧
      ∀ j, α * (2 * μ - α * ∑ j, ∑ ip, g j ip ^ 2) * n *
          (max 0 (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)) ^ 2 ≤
        (∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 := by sorry

end CarbonPricingTraffic
