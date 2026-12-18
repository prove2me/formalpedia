-- Prove2me | Theorems.hex_b2.hex_94.Thm_RobustRegulation_proposition_2
-- name    : RobustRegulation.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:20.676039+00:00
-- url     : https://prove2.me/theorems/b2945995-5aff-5c22-9e90-3f45bf97c201
-- title:
--   Proposition 2 — revenue weight rescales the floor and subsidy
-- statement:
--   Fix $\lambda>0$ and $U\in\mathbb R$ in the revenue-concerns problem. Under unknown and negative selection there is $\underline q_\lambda\in[0,A]$ such that the same floor allocation $\max\{D(c,\theta),\underline q_\lambda\}$ is uniquely optimal in both benchmarks. Under positive selection the unique optimal allocation is $D(c-\mu/\lambda,\theta)$ and can be implemented by a per-unit subsidy $\mu/\lambda$. Uniqueness is modulo $F$-null sets and feasible mechanisms satisfy the aggregate direct-utility constraint.
--
--   Differences from the source:
--   - encoding: Problem (R*) is written with nested suprema and infima. → Worst-case and optimal values use greatest-lower-bound and whole-feasible-class comparison predicates.; reason: This avoids total infimum defaults while retaining the aggregate-utility constraint.
--   - encoding: Allocations agreeing F-almost everywhere are identified (PDF p. 9). → Implementable allocations are required to be F-a.e. measurable (AEMeasurable) rather than Borel measurable everywhere.; reason: The displayed allocations are built from model fields (demand, v) that are constrained only on Θ; a.e.-measurability matches the a.e. identification.
--   - encoding: M₊ and M₋ test against every bounded nondecreasing φ : Θ → ℝ (PDF p. 10). → The test functions are the bounded, measurable, coordinatewise nondecreasing φ on Θ.; reason: E_F[(m−μ)φ] presupposes measurability; every bounded nondecreasing φ is F-a.e. equal to a Borel nondecreasing one (F has a density), so the sets coincide.
-- source:
--   arXiv:2603.15832v2, Proposition 2, printed p. 22, PDF p. 23

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

namespace RobustRegulation

/-- Kang (2026), Proposition 2, printed p. 22 (PDF p. 23). -/
theorem proposition_2 (M : MainModel) (μ lambda U : ℝ) (hμ : 0 < μ)
    (hlambda : 0 < lambda) :
    (∃ floor : ℝ, floor ∈ Set.Icc (0 : ℝ) M.A ∧
      let q0 : ReducedAllocation M := fun θ => max (M.demand M.c θ) floor
      UniquelyRevenueOptimalAllocation M μ lambda U .unknown q0 ∧
      UniquelyRevenueOptimalAllocation M μ lambda U .negative q0) ∧
    let qplus : ReducedAllocation M := fun θ => M.demand (M.c - μ / lambda) θ
    UniquelyRevenueOptimalAllocation M μ lambda U .positive qplus ∧
    LinearPriceImplements M (M.c - μ / lambda) qplus := by sorry

end RobustRegulation
