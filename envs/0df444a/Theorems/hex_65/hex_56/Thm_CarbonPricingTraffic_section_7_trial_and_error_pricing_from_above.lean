-- Prove2me | Theorems.hex_65.hex_56.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing_from_above
-- name    : CarbonPricingTraffic.section_7_trial_and_error_pricing_from_above
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:30:09.516843+00:00
-- url     : https://prove2.me/theorems/6556cdcc-3541-541c-a3d9-a3b0c1794eaf
-- title:
--   Trial-and-error pricing from above converges to $\bar\lambda$
-- statement:
--   This is the counterpart, from above, of trial-and-error carbon pricing. It connects the rule to the interval of market-clearing prices of a tradable credit scheme (Lemma 5.6).
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant emission factors with total emissions $G(z)=\sum_pg_pz_p$, let $B$ be the budget (the number of credits), and for every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. Let
--   $$\bar\lambda=\sup\Big(\{\lambda\ge0:\exists x\in\mathrm{WE}(\lambda),\ G(x)\ge B\}\cup\{0\}\Big)$$
--   be the upper end of the interval of market equilibrium prices of Lemma 5.6. Start at any price $\lambda_0=\Lambda\ge\bar\lambda$ and update
--   $$\lambda_{k+1}=\max\Big(0,\ \lambda_k+\alpha\big(G(x(\lambda_k))-B\big)\Big),\qquad\alpha>0,\quad\alpha\|g\|^2\le\mu.$$
--   Then:
--
--   1. the sequence $(\lambda_k)$ is nonincreasing;
--   2. it never undershoots: $\bar\lambda\le\lambda_k$ for all $k$;
--   3. it converges to $\bar\lambda$.
--
--   Together with trial-and-error from below, which converges up to the minimal implementing price $\underline\lambda$, the same rule finds both ends of the market-price interval $[\underline\lambda,\bar\lambda]$, depending only on whether it starts below or above it.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Lemma 5.6, p. 34 (market equilibrium price interval of tradable credit schemes)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error pricing from above converges to the largest market-clearing price**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40, robust pricing rules; Lemma 5.6, p. 34, the market equilibrium prices of a tradable
credit scheme form the interval `[λ̲, λ̄]` with `λ̄ = sup({λ ≥ 0 | ∃ x ∈ WE(λ) : G(x) ≥ B} ∪ {0})`).
Let `τ` be `μ`-strongly monotone on the feasible set (`μ > 0`), `g` constant emission factors, and
`xs t ∈ WE(τ + t g)` for `t ≥ 0`. Let `λ̄` be the least upper bound above. Start at any
`λ₀ = Λ ≥ λ̄` and update `λ_{k+1} = max(0, λ_k + α (G(x(λ_k)) − B))`, with `α > 0`,
`α ‖g‖² ≤ μ`. Then the prices decrease monotonically, never undershoot (`λ̄ ≤ λ_k`), and converge
to `λ̄`. -/
theorem section_7_trial_and_error_pricing_from_above (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (Λ : ℝ) (hΛ : Mx ≤ Λ) (lam : ℕ → ℝ) (h0 : lam 0 = Λ)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - B))) :
    Antitone lam ∧ (∀ k, Mx ≤ lam k) ∧ Filter.Tendsto lam Filter.atTop (nhds Mx) := by sorry

end CarbonPricingTraffic
