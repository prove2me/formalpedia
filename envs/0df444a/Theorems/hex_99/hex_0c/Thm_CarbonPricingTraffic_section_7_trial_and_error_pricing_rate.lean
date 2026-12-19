-- Prove2me | Theorems.hex_99.hex_0c.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing_rate
-- name    : CarbonPricingTraffic.section_7_trial_and_error_pricing_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:18:37.325243+00:00
-- url     : https://prove2.me/theorems/990ccf3a-1459-50ed-9f5e-cf0e24cc3eca
-- title:
--   Trial-and-error carbon pricing: $O(1/n)$ budget violation
-- statement:
--   This result gives a quantitative rate for trial-and-error carbon pricing.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant emission factors with total emissions $G(z)=\sum_pg_pz_p$, let $B$ be a budget, and for every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. Let $m$ be the minimal price at which every equilibrium meets $B$. The regulator starts at $\lambda_0=0$ and updates
--   $$\lambda_{k+1}=\max\Big(0,\ \lambda_k+\alpha\big(G(x(\lambda_k))-B\big)\Big),\qquad\alpha>0,\quad\alpha\|g\|^2\le\mu.$$
--   Then for every $n\ge0$,
--   $$G(x(\lambda_n))-B\le\frac{m}{\alpha\,(n+1)}.$$
--
--   So the excess emissions vanish at rate $O(1/n)$. To guarantee a violation of at most $\varepsilon$, it suffices to run $n\ge m/(\alpha\varepsilon)$ rounds. This complements the convergence $\lambda_n\to m$ and the bit-complexity analysis of the binary search in the paper.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Lemma 4.1, p. 25 (monotonicity of total externality)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Rate of trial-and-error carbon pricing** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "It would be useful to develop
pricing rules that are robust to ... uncertain travel-time and emission parameters"; Lemma 4.1, p.
25, monotonicity of the total externality). In the setting of trial-and-error pricing (`τ`
`μ`-strongly monotone, constant factors `g`, equilibria `xs t ∈ WE(τ + t g)` for `t ≥ 0`, minimal
implementing price `m`, `λ₀ = 0`, `λ_{k+1} = max(0, λ_k + α (G(x(λ_k)) − B))`, `α > 0`,
`α ‖g‖² ≤ μ`), the budget violation decays at rate `1/n`: for every `n`,
`G(x(λ_n)) − B ≤ m / (α (n + 1))`. -/
theorem section_7_trial_and_error_pricing_rate (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (lam : ℕ → ℝ) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - B))) :
    ∀ n : ℕ, N.G1 g (xs (lam n)) - B ≤ m / (α * ((n : ℝ) + 1)) := by sorry

end CarbonPricingTraffic
