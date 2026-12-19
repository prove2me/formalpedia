-- Prove2me | Theorems.hex_84.hex_11.Thm_CarbonPricingTraffic_section_7_robust_budget_certificate
-- name    : CarbonPricingTraffic.section_7_robust_budget_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:48:41.462555+00:00
-- url     : https://prove2.me/theorems/84119e6f-56d3-5cd7-8a7e-ddc8496cf7dc
-- title:
--   Robust budget certificate: slack $\delta \ge \varepsilon\sqrt{|P|}\,\|g\|/\mu$ in the nominal model guarantees the true budget
-- statement:
--   A carbon price computed from an imperfect travel-time model still implements the emission budget in reality, provided the model's equilibrium meets the budget with enough slack. The required slack is explicit: proportional to the model error and the size of the emission factors, and inversely proportional to the strong-monotonicity constant of the true travel times. This is a robust pricing rule in the sense asked for in the conclusion of the paper.
--
--   Let $P$ be the set of commodity–path pairs, $F$ the set of feasible flows, and $g$ the emission factors, with total emission $G(z)=\sum_p g_p z_p$. Let the true travel times $\tau$ be $\mu$-strongly monotone on $F$ for some $\mu>0$:
--   $$\mu\,\|x-y\|_2^2\le\langle\tau(x)-\tau(y),\,x-y\rangle\qquad(x,y\in F).$$
--   Let $\hat\tau$ be a nominal travel-time model with uniform error at most $\varepsilon$:
--   $$|\hat\tau_p(z)-\tau_p(z)|\le\varepsilon\qquad\text{for all } p\in P,\ z\in F .$$
--   Fix a price $\lambda$, a budget $B$ and a slack $\delta\ge0$. Suppose $x$ is a Wardrop equilibrium of the nominal priced costs $\hat\tau_p+\lambda g_p$ with
--   $$G(x)\le B-\delta .$$
--   If
--   $$|P|\,\varepsilon^2\,\|g\|_2^2\le\mu^2\delta^2,$$
--   then every Wardrop equilibrium $y$ of the true priced costs $\tau_p+\lambda g_p$ satisfies $G(y)\le B$.
--
--   So a regulator who computes equilibria in an approximate model can certify the true budget by checking the slack condition $\delta\ge\varepsilon\sqrt{|P|}\,\|g\|_2/\mu$ at the computed equilibrium.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Section 7 (p. 40, robustness to uncertain travel-time parameters); Definition 2.2 (p. 9, implementing a budget).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A robust implementation certificate under travel-time uncertainty** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "It
would be useful to develop pricing rules that are robust to equilibrium selection and to uncertain
travel-time and emission parameters"; Definition 2.2, p. 9, implementing a budget). Let the true travel
times `τ` be `μ`-strongly monotone on the feasible set (`μ ‖x − y‖² ≤ ⟨τ(x) − τ(y), x − y⟩`,
`μ > 0`), and let a nominal model `τ̂` deviate from `τ` by at most `ε` on every path and every
feasible flow (`|τ̂_p(z) − τ_p(z)| ≤ ε`). Let `x` be an equilibrium of the nominal model at price
`λ` (`x ∈ WE(τ̂ + λ g)`) that meets the budget `B` with slack `δ ≥ 0`, i.e. `G(x) ≤ B − δ`. If
`|P| ε² ‖g‖² ≤ μ² δ²`, then every true equilibrium `y ∈ WE(τ + λ g)` respects the budget:
`G(y) ≤ B`. -/
theorem section_7_robust_budget_certificate (N : Inst) (τ τhat : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (ε δ B l : ℝ) (hδ : 0 ≤ δ)
    (hε : ∀ z ∈ N.feasible, ∀ ip, |τhat z ip - τ z ip| ≤ ε)
    (hmargin : (Fintype.card N.Path : ℝ) * ε ^ 2 * ∑ ip, g ip ^ 2 ≤ μ ^ 2 * δ ^ 2)
    (x : N.Flow) (hx : x ∈ N.WE1 τhat g l) (hxB : N.G1 g x ≤ B - δ) :
    ∀ y ∈ N.WE1 τ g l, N.G1 g y ≤ B := by sorry

end CarbonPricingTraffic
