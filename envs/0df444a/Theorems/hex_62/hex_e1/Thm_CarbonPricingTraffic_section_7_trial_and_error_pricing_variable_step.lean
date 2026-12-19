-- Prove2me | Theorems.hex_62.hex_e1.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing_variable_step
-- name    : CarbonPricingTraffic.section_7_trial_and_error_pricing_variable_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:09:54.734122+00:00
-- url     : https://prove2.me/theorems/62e192d0-6ab8-5e1e-a994-797417c84f9e
-- title:
--   Trial-and-error carbon pricing with variable step sizes
-- statement:
--   This result extends trial-and-error carbon pricing to step sizes that vary from round to round. A regulator who observes only realized total emissions may shrink its step size over time and still reach the minimal price that implements the budget, as long as the steps do not shrink too fast.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant per-unit emission factors with total emissions $G(z)=\sum_pg_pz_p$, and let $B$ be an emission budget. For every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. Let $m$ be the minimal implementing price, i.e. the least $t\ge0$ such that every equilibrium at price $t$ satisfies $G\le B$.
--
--   Start from $\lambda_0=0$ and update
--   $$\lambda_{k+1}=\max\Big(0,\ \lambda_k+\alpha_k\big(G(x(\lambda_k))-B\big)\Big),$$
--   with step sizes $\alpha_k>0$ satisfying
--   $$\alpha_k\|g\|^2\le\mu\quad\text{for all }k,\qquad \sum_{k=0}^\infty\alpha_k=\infty.$$
--   Then:
--
--   1. the sequence $(\lambda_k)$ is nondecreasing;
--   2. it never overshoots: $\lambda_k\le m$ for all $k$;
--   3. it converges to the minimal price: $\lambda_k\to m$.
--
--   The constant step rule is the special case $\alpha_k\equiv\alpha$. Divergent schedules such as $\alpha_k=\alpha_0/(k+1)$ are allowed, which is the usual setting when emission observations are averaged or damped over time.
--
--   **Formalization Note** The divergence condition is stated as `¬ Summable α`, which for positive steps is equivalent to $\sum_k\alpha_k=\infty$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules under uncertain travel-time and emission parameters); Lemma 4.1 and Remark 4.1, p. 25 (monotonicity and search for the minimal price)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error carbon pricing with variable step sizes** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: robust pricing rules
under uncertain parameters; Lemma 4.1 and Remark 4.1, p. 25, monotonicity of the total externality
and the search for the minimal price). Let `τ` be `μ`-strongly monotone on the feasible set
(`μ > 0`), `g` constant emission factors, `B` a budget, `xs t ∈ WE(τ + t g)` for every `t ≥ 0`, and
`m` the minimal price implementing `B`. Starting from `λ₀ = 0`, update
`λ_{k+1} = max(0, λ_k + α_k (G(x(λ_k)) − B))` with steps `α_k > 0`, `α_k ‖g‖² ≤ μ` and
`∑ α_k = ∞` (not summable). Then the prices increase monotonically, never overshoot (`λ_k ≤ m`), and
converge to `m`. -/
theorem section_7_trial_and_error_pricing_variable_step (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B : ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαK : ∀ k, α k * ∑ ip, g ip ^ 2 ≤ μ) (hdiv : ¬ Summable α)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (lam : ℕ → ℝ) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α k * (N.G1 g (xs (lam k)) - B))) :
    Monotone lam ∧ (∀ k, lam k ≤ m) ∧ Filter.Tendsto lam Filter.atTop (nhds m) := by sorry

end CarbonPricingTraffic
