-- Prove2me | Theorems.hex_b2.hex_f8.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing_iteration_complexity
-- name    : CarbonPricingTraffic.section_7_trial_and_error_pricing_iteration_complexity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:51:56.921484+00:00
-- url     : https://prove2.me/theorems/b2f80564-9963-5996-aec7-cf9b3c67e357
-- title:
--   Trial-and-error pricing: exponential decay and iteration count
-- statement:
--   This result gives an exponential decay bound and an explicit iteration count for single-pollutant trial-and-error carbon pricing when emissions react strictly to the price.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). Let $g\in\mathbb R^P$ be constant emission factors with total emissions $G(z)=\sum_pg_pz_p$. For every price $t\ge0$, fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. Let $m$ be the minimal price at which every equilibrium meets the budget $B$. Start from $\lambda_0=0$ and update
--   $$\lambda_{k+1}=\max\Big(0,\ \lambda_k+\alpha\big(G(x(\lambda_k))-B\big)\Big),\qquad\alpha>0,\quad\alpha\|g\|^2\le\mu.$$
--   Assume that below $m$ the emissions decrease at rate at least $\kappa$:
--   $$G(x(s))-G(x(t))\ge\kappa\,(t-s)\qquad\text{for }0\le s\le t\le m.$$
--   Then:
--
--   1. for every $k\ge0$,
--   $$m-\lambda_k\le e^{-\alpha\kappa k}\,m;$$
--   2. for every accuracy $\varepsilon>0$ and every $k$ with $\alpha\kappa\,k\ge\log(m/\varepsilon)$, we have $m-\lambda_k\le\varepsilon$.
--
--   Hence $O\bigl(\tfrac1{\alpha\kappa}\log\tfrac m\varepsilon\bigr)$ rounds of price adjustment bring the price within $\varepsilon$ of the minimal implementing price, from below.
--
--   **Formalization Note** Lean's `Real.log` is $0$ at $0$. When $m=0$, the condition in part 2 reads $0\le\alpha\kappa k$, and the conclusion still holds.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Iteration complexity of single-pollutant trial-and-error pricing under a strict emission response: `m − λ_k ≤ exp(−α κ k) m`, and `m − λ_k ≤ ε` as soon as `α κ k ≥ log(m / ε)`. -/
theorem section_7_trial_and_error_pricing_iteration_complexity (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (κ : ℝ)
    (hdec : ∀ s t, 0 ≤ s → s ≤ t → t ≤ m →
      κ * (t - s) ≤ N.G1 g (xs s) - N.G1 g (xs t))
    (lam : ℕ → ℝ) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - B))) :
    (∀ k : ℕ, m - lam k ≤ Real.exp (-(α * κ * k)) * m) ∧
    (∀ ε > 0, ∀ k : ℕ, Real.log (m / ε) ≤ α * κ * k → m - lam k ≤ ε) := by sorry

end CarbonPricingTraffic
