-- Prove2me | Theorems.hex_c7.hex_b2.Thm_RobustRegulation_theorem_2_prime
-- name    : RobustRegulation.theorem_2_prime
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:28.407859+00:00
-- url     : https://prove2.me/theorems/c7b20d78-bb6b-53d7-b4b8-a5668f055296
-- title:
--   Theorem 2’ — positive selection gives the same ceiling; negative selection gives the $\mu$ tax
-- statement:
--   In the negative-externality model with $\mu>0$: (a) under positive selection there is $\overline q\in[0,A]$ such that the unique optimum is exactly the unknown-selection ceiling allocation $q_+^*=q_0^*=\min\{D(c,\theta),\overline q\}$; (b) under negative selection the unique optimum is $q_-^*(\theta)=D(c+\mu,\theta)$ and is implemented by the per-unit tax $\mu$. Uniqueness is modulo $F$-null sets.
--
--   Differences from the source:
--   - encoding: The source displays the max–min problem and uses the demand symbol D. → Infima are represented by greatest-lower-bound predicates and demand is constrained to be the unique linear-price maximizer.; reason: This avoids total-function default values while denoting the same mathematical objects.
--   - encoding: Allocations agreeing F-almost everywhere are identified (PDF p. 9). → Implementable allocations are required to be F-a.e. measurable (AEMeasurable) rather than Borel measurable everywhere.; reason: The displayed allocations are built from model fields (demand, v) that are constrained only on Θ; a.e.-measurability matches the a.e. identification.
--   - encoding: M₊ and M₋ test against every bounded nondecreasing φ : Θ → ℝ (PDF p. 10). → The test functions are the bounded, measurable, coordinatewise nondecreasing φ on Θ.; reason: E_F[(m−μ)φ] presupposes measurability; every bounded nondecreasing φ is F-a.e. equal to a Borel nondecreasing one (F has a density), so the sets coincide.
-- source:
--   arXiv:2603.15832v2, Theorem 2’, printed p. 19, PDF p. 20

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

namespace RobustRegulation

/-- Kang (2026), Theorem 2', printed p. 19 (PDF p. 20). -/
theorem theorem_2_prime (M : MainModel) (μ : ℝ) (hμ : 0 < μ) :
    (∃ ceiling : ℝ, ceiling ∈ Set.Icc (0 : ℝ) M.A ∧
      let q0 : ReducedAllocation M := fun θ => min (M.demand M.c θ) ceiling
      UniquelyRobustlyOptimal M μ .negative .unknown q0 ∧
      UniquelyRobustlyOptimal M μ .negative .positive q0) ∧
    let qminus : ReducedAllocation M := fun θ => M.demand (M.c + μ) θ
    UniquelyRobustlyOptimal M μ .negative .negative qminus ∧
    LinearPriceImplements M (M.c + μ) qminus := by sorry

end RobustRegulation
