-- Prove2me | Theorems.hex_bc.hex_e6.Thm_CarbonPricingTraffic_theorem_3_2_pareto_reduction
-- name    : CarbonPricingTraffic.theorem_3_2_pareto_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T00:12:10.309023+00:00
-- url     : https://prove2.me/theorems/bce64a83-7201-5c2f-861f-2e3d8c4d6e98
-- title:
--   Theorem 3.2 (proof): it suffices to implement Pareto-minimal budgets
-- statement:
--   Consider a network instance with feasible flows $\mathcal F$, travel times $\tau$, and constant nonnegative externality factors $g_{i,p,j}\ge0$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}\,x_{i,p}$.
--
--   1. Every feasible budget vector $B$ dominates a Pareto-minimal one: there is a Pareto-minimal budget vector $B'$ with $B'\le B$ componentwise.
--   2. Implementability is inherited by larger budgets: if $B'\le B$, $B\ge0$ and $B'$ is implementable, then $B$ is implementable.
--   3. Consequently, if every Pareto-minimal budget vector is implementable, then every feasible budget vector is implementable.
--
--   This is the opening reduction of the proof of Theorem 3.2: "It suffices to show that every Pareto-minimal budget vector is implementable." The Pareto-minimal $B'$ is obtained as $B'=G(x_0)$ for a flow $x_0$ minimizing $\sum_jG_j$ over the compact set of feasible flows respecting $B$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.2, first sentence, p. 11

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The reduction to Pareto-minimal budgets in the proof of Theorem 3.2** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 11: "It
suffices to show that every Pareto-minimal budget vector is implementable"). For constant
nonnegative externality factors `g0`:
1. every feasible budget vector `B` dominates a Pareto-minimal budget vector `B' ≤ B`;
2. implementability is inherited upwards: if `B' ≤ B`, `B ≥ 0` and `B'` is implementable,
   then so is `B`.
Hence, if every Pareto-minimal budget vector is implementable, so is every feasible one. -/
theorem theorem_3_2_pareto_reduction (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) :
    (∀ B : J → ℝ, N.BudgetFeasible (Inst.constExt g0) B →
      ∃ B' : J → ℝ, N.ParetoMinimal (Inst.constExt g0) B' ∧ B' ≤ B) ∧
    (∀ B B' : J → ℝ, B' ≤ B → (∀ j, 0 ≤ B j) →
      N.BudgetImplementable τ (Inst.constExt g0) B' →
      N.BudgetImplementable τ (Inst.constExt g0) B) ∧
    ((∀ B : J → ℝ, N.ParetoMinimal (Inst.constExt g0) B →
        N.BudgetImplementable τ (Inst.constExt g0) B) →
      ∀ B : J → ℝ, N.BudgetFeasible (Inst.constExt g0) B →
        N.BudgetImplementable τ (Inst.constExt g0) B) := by sorry

end CarbonPricingTraffic
