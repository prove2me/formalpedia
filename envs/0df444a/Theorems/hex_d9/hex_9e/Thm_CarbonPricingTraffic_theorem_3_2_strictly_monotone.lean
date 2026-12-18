-- Prove2me | Theorems.hex_d9.hex_9e.Thm_CarbonPricingTraffic_theorem_3_2_strictly_monotone
-- name    : CarbonPricingTraffic.theorem_3_2_strictly_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:54:32.220053+00:00
-- url     : https://prove2.me/theorems/d99efe17-8db3-5f09-b745-d33ed33e708e
-- title:
--   Strictly monotone travel times: every feasible budget is strictly implementable
-- statement:
--   Let the travel times $\tau$ be continuous and **strictly monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle>0\qquad\text{for all distinct }x,y\in F,$$
--   and let the externality functions be constant, $g_{i,p,j}(x)=g^0_{i,p,j}$, with any number of externality classes. Then **every** feasible budget vector $B\in\mathbb R^J_{\ge0}$ is strictly implementable. That is, there is a price vector $\lambda\in\mathbb R^J_{\ge0}$ such that $\mathrm{WE}(\lambda)$ contains a flow respecting $B$, and every $x\in\mathrm{WE}(\lambda)$ satisfies $G_j(x)\le B_j$ for all $j$.
--
--   For continuous travel times and constant externalities, Theorem 3.2 shows that every feasible budget is implementable, and Theorem 3.3 that every extremal budget is strictly implementable. Example 3.2 shows that a Pareto-minimal budget need not be strictly implementable when travel times are constant (zero). Strict monotonicity of the travel times closes this gap: it makes the equilibrium unique for every price, so implementability and strict implementability coincide.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.2 (p. 11), Theorem 3.3 (p. 12) and Example 3.2 (p. 13); strengthened under strictly monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Theorem 3.2 with strict implementability for strictly monotone travel times** (strengthening
of Theorem 3.2, p. 11, of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, which gives implementability, and complement to Theorem 3.3, p. 12,
and Example 3.2, p. 13, where strict implementability fails for non-extremal budgets). Let `τ` be
continuous and strictly monotone on `F` (`⟨τ(x) − τ(y), x − y⟩ > 0` for distinct `x, y ∈ F`) and let
the externalities be constant. Then every feasible budget vector `B` is strictly implementable. -/
theorem theorem_3_2_strictly_monotone (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (B : J → ℝ) (hB : N.BudgetFeasible (Inst.constExt g0) B) :
    N.StrictlyImplementable τ (Inst.constExt g0) B := by sorry

end CarbonPricingTraffic
