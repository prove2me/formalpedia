-- Prove2me | Theorems.hex_8a.hex_1f.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing
-- name    : CarbonPricingTraffic.section_7_trial_and_error_pricing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:16:00.429058+00:00
-- url     : https://prove2.me/theorems/8a1f63b6-114b-5a41-96a1-5bb67f7f3d40
-- title:
--   Trial-and-error carbon pricing converges to the minimal price
-- statement:
--   This result gives a pricing rule that needs no knowledge of the travel-time functions: a regulator who observes only realized total emissions can adjust the carbon price by trial and error, and still reach the minimal price that implements the budget.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant per-unit emission factors with total emissions $G(z)=\sum_pg_pz_p$, and let $B$ be an emission budget. For every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. Let $m$ be the minimal implementing price, i.e. the least $t\ge0$ such that every equilibrium at price $t$ satisfies $G\le B$.
--
--   Start from $\lambda_0=0$ and update
--   $$\lambda_{k+1}=\max\Big(0,\ \lambda_k+\alpha\big(G(x(\lambda_k))-B\big)\Big),$$
--   with a step size $\alpha>0$ satisfying $\alpha\|g\|^2\le\mu$. Then:
--
--   1. the sequence $(\lambda_k)$ is nondecreasing;
--   2. it never overshoots: $\lambda_k\le m$ for all $k$;
--   3. it converges to the minimal price: $\lambda_k\to m$.
--
--   So the rule "raise the price in proportion to the observed excess emissions" reaches the minimal implementing price from below. It never charges more than necessary along the way, and the only model knowledge it needs is a bound on $\|g\|^2/\mu$ to choose the step size.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules under uncertain travel-time and emission parameters); Lemma 4.1 and Remark 4.1, p. 25 (monotonicity and search for the minimal price)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error carbon pricing converges to the minimal price** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "It
would be useful to develop pricing rules that are robust to ... uncertain travel-time and emission
parameters"; Lemma 4.1 and Remark 4.1, p. 25, monotonicity of the total externality and the search
for the minimal price). Let `τ` be `μ`-strongly monotone on the feasible set (`μ > 0`), `g` constant
emission factors, `B` a budget, and `xs t ∈ WE(τ + t g)` an equilibrium for every price `t ≥ 0`.
Let `m` be the minimal price implementing `B` (`IsLeast` of the prices `t ≥ 0` at which every
equilibrium meets `B`). Starting from `λ₀ = 0`, the regulator updates the price from observed
emissions only, `λ_{k+1} = max(0, λ_k + α (G(x(λ_k)) − B))`, with a step `α > 0` such that
`α ‖g‖² ≤ μ`. Then the prices increase monotonically, never overshoot (`λ_k ≤ m`), and converge to
`m`. -/
theorem section_7_trial_and_error_pricing (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (lam : ℕ → ℝ) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - B))) :
    Monotone lam ∧ (∀ k, lam k ≤ m) ∧ Filter.Tendsto lam Filter.atTop (nhds m) := by sorry

end CarbonPricingTraffic
