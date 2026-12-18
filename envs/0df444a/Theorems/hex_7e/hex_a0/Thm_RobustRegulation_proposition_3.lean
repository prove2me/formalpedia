-- Prove2me | Theorems.hex_7e.hex_a0.Thm_RobustRegulation_proposition_3
-- name    : RobustRegulation.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:12.746511+00:00
-- url     : https://prove2.me/theorems/7ea05875-92ef-50fe-94ff-2e347235bed0
-- title:
--   Proposition 3 — bounded support gives the unique two-tier threshold allocation
-- statement:
--   Suppose $0\le\underline\xi\le\mu\le\overline\xi$. Under unknown selection with the bounded-support ambiguity set, there is $\underline q\in[0,A]$ such that the unique robustly optimal allocation is
--   $$q_0^*(\theta;\underline\xi,\overline\xi)=\max\{D(c-\underline\xi,\theta),\min\{\underline q,D(c-\overline\xi,\theta)\}\}.$$
--   The lower and upper support endpoints, both nested truncations, and uniqueness modulo $F$-null sets are retained.
--
--   Differences from the source:
--   - encoding: Bounded support is stated for ξ and then for the corresponding conditional means. → The ambiguity set is encoded directly by the same F-a.e. conditional-mean bounds.; reason: The robust objective depends on the joint law only through those conditional means.
--   - encoding: Allocations agreeing F-almost everywhere are identified (PDF p. 9). → Implementable allocations are required to be F-a.e. measurable (AEMeasurable) rather than Borel measurable everywhere.; reason: The displayed allocations are built from model fields (demand, v) that are constrained only on Θ; a.e.-measurability matches the a.e. identification.
-- source:
--   arXiv:2603.15832v2, Proposition 3, printed p. 23, PDF p. 24

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

namespace RobustRegulation

/-- Kang (2026), Proposition 3, printed p. 23 (PDF p. 24). -/
theorem proposition_3 (M : MainModel) (μ ξlower ξupper : ℝ) (hμ : 0 < μ)
    (hlower : 0 ≤ ξlower) (hlower_mean : ξlower ≤ μ) (hmean_upper : μ ≤ ξupper) :
    ∃ threshold : ℝ, threshold ∈ Set.Icc (0 : ℝ) M.A ∧
      let q0 : ReducedAllocation M := fun θ =>
        max (M.demand (M.c - ξlower) θ)
          (min threshold (M.demand (M.c - ξupper) θ))
      UniquelyBoundedRobustlyOptimal M μ .unknown ξlower ξupper q0 := by sorry

end RobustRegulation
