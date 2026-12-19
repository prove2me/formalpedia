-- Prove2me | Theorems.hex_ad.hex_0a.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing_global_variable_step
-- name    : CarbonPricingTraffic.section_7_trial_and_error_pricing_global_variable_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:18:40.166938+00:00
-- url     : https://prove2.me/theorems/ad0a876e-288d-5125-8a01-41a055a94075
-- title:
--   Trial-and-error pricing with variable steps reaches a market equilibrium from any start
-- statement:
--   This result shows that trial-and-error carbon pricing reaches a market equilibrium of the tradable credit scheme from any initial price, also when the step size varies from round to round.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant per-unit emission factors with total emissions $G(z)=\sum_pg_pz_p$, and let $B$ be an emission budget. For every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. By Lemma 5.6 of the source, the market-equilibrium prices form an interval $[\underline\lambda,\bar\lambda]$. Here:
--
--   1. $\underline\lambda=m$ is the least $t\ge0$ such that every equilibrium at price $t$ satisfies $G\le B$;
--   2. $\bar\lambda=\sup\big(\{t\ge0:\exists y\in\mathrm{WE}(\tau+tg),\ G(y)\ge B\}\cup\{0\}\big)$.
--
--   Start at any price $\lambda_0=\Lambda\ge0$ and update
--   $$\lambda_{k+1}=\max\Big(0,\ \lambda_k+\alpha_k\big(G(x(\lambda_k))-B\big)\Big),$$
--   with steps $\alpha_k>0$, $\alpha_k\|g\|^2\le\mu$ for all $k$, and $\sum_k\alpha_k=\infty$. Then $\lambda_k\to L$ for some $L$ with
--   $$\underline\lambda\le L\le\bar\lambda,\qquad G(x(L))\le B,\qquad L\,\big(B-G(x(L))\big)=0,$$
--   so $(x(L),L)$ is a market equilibrium.
--
--   This generalizes the constant-step result to arbitrary divergent step schedules, for example $\alpha_k=\alpha_0/(k+1)$.
--
--   **Formalization Note** $\underline\lambda$ and $\bar\lambda$ are given through `IsLeast` and `IsLUB`, and the divergence condition is stated as `¬ Summable α`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Lemma 5.6, p. 34 (market equilibrium price interval)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error pricing with variable steps converges to a market equilibrium from any
initial price** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, p. 40, robust pricing rules; Lemma 5.6, p. 34, the market equilibrium
prices of a tradable credit scheme `(B, g)` form the interval `[λ̲, λ̄]`). Let `τ` be `μ`-strongly
monotone on the feasible set (`μ > 0`), `g` constant emission factors, `xs t ∈ WE(τ + t g)` for
`t ≥ 0`, `m = λ̲` the minimal price at which every equilibrium meets `B`, and `λ̄` the least upper
bound of `{t ≥ 0 | ∃ y ∈ WE(t), G(y) ≥ B} ∪ {0}`. For any initial price `Λ ≥ 0`, the rule
`λ_{k+1} = max(0, λ_k + α_k (G(x(λ_k)) − B))` with `α_k > 0`, `α_k ‖g‖² ≤ μ` and `Σ α_k = ∞`
(not summable) converges to a price `L ∈ [λ̲, λ̄]` that, with the flow `x(L)`, is a market
equilibrium: `G(x(L)) ≤ B` and `L (B − G(x(L))) = 0`. -/
theorem section_7_trial_and_error_pricing_global_variable_step (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B : ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαK : ∀ k, α k * ∑ ip, g ip ^ 2 ≤ μ) (hdiv : ¬ Summable α)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (lam : ℕ → ℝ) (h0 : lam 0 = Λ)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α k * (N.G1 g (xs (lam k)) - B))) :
    ∃ L : ℝ, Filter.Tendsto lam Filter.atTop (nhds L) ∧ m ≤ L ∧ L ≤ Mx ∧
      N.G1 g (xs L) ≤ B ∧ L * (B - N.G1 g (xs L)) = 0 := by sorry

end CarbonPricingTraffic
