-- Prove2me | Theorems.hex_b0.hex_57.Thm_CarbonPricingTraffic_section_7_robust_budget_certificate_factors
-- name    : CarbonPricingTraffic.section_7_robust_budget_certificate_factors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:05:05.953478+00:00
-- url     : https://prove2.me/theorems/b057c55f-18c8-5257-b249-cd7c86299824
-- title:
--   Robust budget certificate under travel-time and emission-factor errors
-- statement:
--   This is a robust version of budget implementation (Definition 2.2) that accounts at once for errors in the travel-time model and in the emission factors.
--
--   Let $\tau$ be the true travel-time function, $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$):
--   $$\mu\,\|x-y\|^2\le\langle\tau(x)-\tau(y),\,x-y\rangle\qquad(x,y\in F),$$
--   and let $g\in\mathbb R^{P}$ be the true per-unit emission factors. A planner works with a nominal model:
--
--   1. travel times $\hat\tau$ with $|\hat\tau_p(z)-\tau_p(z)|\le\varepsilon$ for every path $p$ and every feasible flow $z$;
--   2. estimated emission factors $\hat g$ with $|\hat g_p-g_p|\le\eta$ for every path $p$.
--
--   Let $D=\sum_i d_i$ be the total demand and fix a carbon price $\lambda\ge 0$. Suppose $x\in\mathrm{WE}(\hat\tau+\lambda\hat g)$ is a nominal equilibrium whose estimated emissions meet the budget $B$ with slack $\delta$, i.e. $\hat G(x)=\sum_p\hat g_p x_p\le B-\delta$. If
--   $$\eta D\le\delta\qquad\text{and}\qquad |P|\,(\varepsilon+\lambda\eta)^2\,\|g\|^2\le\mu^2\,(\delta-\eta D)^2,$$
--   then every true equilibrium $y\in\mathrm{WE}(\tau+\lambda g)$ respects the budget:
--   $$G(y)=\sum_p g_p\,y_p\le B.$$
--
--   The slack $\delta$ is split into two parts. The part $\eta D$ absorbs the error in the planner's own emission estimate of the nominal flow. The rest, $\delta-\eta D$, absorbs how far the true equilibrium flow can move away from the nominal one. This gives a checkable certificate that a price computed from an imperfect model still implements the budget.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules under uncertain travel-time and emission parameters); Definition 2.2, p. 9; Lemma 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A robust implementation certificate under travel-time and emission-factor uncertainty**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40: "It would be useful to develop pricing rules that are robust to equilibrium
selection and to uncertain travel-time and emission parameters"; Definition 2.2, p. 9, implementing a
budget; Lemma 3.1, p. 10). Let the true travel times `τ` be `μ`-strongly monotone on the feasible set
(`μ > 0`) and `g` the true emission factors. A planner uses a nominal model with travel times `τ̂`,
`|τ̂_p(z) − τ_p(z)| ≤ ε` for every path `p` and feasible flow `z`, and estimated factors `ĝ`,
`|ĝ_p − g_p| ≤ η` for every path. Let `D = ∑_i d_i` be the total demand, `λ ≥ 0` a price, and `x` a
nominal equilibrium (`x ∈ WE(τ̂ + λ ĝ)`) whose estimated emissions meet the budget with slack `δ`:
`Ĝ(x) = ∑_p ĝ_p x_p ≤ B − δ`. If `η D ≤ δ` and `|P| (ε + λ η)² ‖g‖² ≤ μ² (δ − η D)²`, then every
true equilibrium `y ∈ WE(τ + λ g)` respects the budget: `G(y) = ∑_p g_p y_p ≤ B`. -/
theorem section_7_robust_budget_certificate_factors (N : Inst) (τ τhat : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g ghat : N.Path → ℝ) (ε η δ B l : ℝ) (hl : 0 ≤ l)
    (hε : ∀ z ∈ N.feasible, ∀ ip, |τhat z ip - τ z ip| ≤ ε)
    (hη : ∀ ip, |ghat ip - g ip| ≤ η)
    (hslack : η * ∑ i, N.d i ≤ δ)
    (hmargin : (Fintype.card N.Path : ℝ) * (ε + l * η) ^ 2 * ∑ ip, g ip ^ 2 ≤
      μ ^ 2 * (δ - η * ∑ i, N.d i) ^ 2)
    (x : N.Flow) (hx : x ∈ N.WE1 τhat ghat l) (hxB : N.G1 ghat x ≤ B - δ) :
    ∀ y ∈ N.WE1 τ g l, N.G1 g y ≤ B := by sorry

end CarbonPricingTraffic
