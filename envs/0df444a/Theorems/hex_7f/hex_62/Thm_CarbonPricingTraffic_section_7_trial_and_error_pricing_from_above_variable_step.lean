-- Prove2me | Theorems.hex_7f.hex_62.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing_from_above_variable_step
-- name    : CarbonPricingTraffic.section_7_trial_and_error_pricing_from_above_variable_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:15:39.503485+00:00
-- url     : https://prove2.me/theorems/7f628db7-36de-507e-a90d-d22c04a61904
-- title:
--   Trial-and-error pricing from above with variable step sizes
-- statement:
--   This result extends trial-and-error pricing started from a high price to step sizes that vary from round to round.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant per-unit emission factors with total emissions $G(z)=\sum_pg_pz_p$, and let $B$ be an emission budget. For every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. As in Lemma 5.6 of the source, let
--   $$\bar\lambda=\sup\Big(\{\lambda\ge0:\ \exists x\in\mathrm{WE}(\tau+\lambda g)\text{ with }G(x)\ge B\}\cup\{0\}\Big)$$
--   be the largest market-equilibrium price of the tradable credit scheme.
--
--   Start at any price $\lambda_0=\Lambda\ge\bar\lambda$ and update
--   $$\lambda_{k+1}=\max\Big(0,\ \lambda_k+\alpha_k\big(G(x(\lambda_k))-B\big)\Big),$$
--   with step sizes $\alpha_k>0$ such that $\alpha_k\|g\|^2\le\mu$ for all $k$ and $\sum_k\alpha_k=\infty$. Then:
--
--   1. the sequence $(\lambda_k)$ is nonincreasing;
--   2. it never undershoots: $\bar\lambda\le\lambda_k$ for all $k$;
--   3. it converges to $\bar\lambda$.
--
--   So a regulator who starts with a price that is too high and lowers it in proportion to the observed slack in the budget reaches the largest market-clearing price. Any divergent schedule of admissible step sizes works, for example $\alpha_k=\alpha_0/(k+1)$.
--
--   **Formalization Note** $\bar\lambda$ is given through `IsLUB`, and the divergence condition is stated as `¬ Summable α`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Lemma 5.6, p. 34 (interval of market equilibrium prices, upper end)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error pricing from above with variable step sizes** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40, robust
pricing rules; Lemma 5.6, p. 34, the market equilibrium prices of a tradable credit scheme form the
interval `[λ̲, λ̄]` with `λ̄ = sup({λ ≥ 0 | ∃ x ∈ WE(λ) : G(x) ≥ B} ∪ {0})`). Let `τ` be
`μ`-strongly monotone on the feasible set (`μ > 0`), `g` constant emission factors, and
`xs t ∈ WE(τ + t g)` for `t ≥ 0`. Let `λ̄` be the least upper bound above. Start at any
`λ₀ = Λ ≥ λ̄` and update `λ_{k+1} = max(0, λ_k + α_k (G(x(λ_k)) − B))`, with `α_k > 0`,
`α_k ‖g‖² ≤ μ` and `Σ α_k = ∞` (not summable). Then the prices decrease monotonically, never
undershoot (`λ̄ ≤ λ_k`), and converge to `λ̄`. -/
theorem section_7_trial_and_error_pricing_from_above_variable_step (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B : ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαK : ∀ k, α k * ∑ ip, g ip ^ 2 ≤ μ) (hdiv : ¬ Summable α)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (Λ : ℝ) (hΛ : Mx ≤ Λ) (lam : ℕ → ℝ) (h0 : lam 0 = Λ)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α k * (N.G1 g (xs (lam k)) - B))) :
    Antitone lam ∧ (∀ k, Mx ≤ lam k) ∧ Filter.Tendsto lam Filter.atTop (nhds Mx) := by sorry

end CarbonPricingTraffic
