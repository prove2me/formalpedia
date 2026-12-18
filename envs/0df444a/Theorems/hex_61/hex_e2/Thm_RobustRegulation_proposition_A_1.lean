-- Prove2me | Theorems.hex_61.hex_e2.Thm_RobustRegulation_proposition_A_1
-- name    : RobustRegulation.proposition_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:13.495478+00:00
-- url     : https://prove2.me/theorems/61e2bf49-8880-5635-98f7-6a956e741ade
-- title:
--   Proposition A.1 — the lower-bound subsidy plus floor is asymptotically optimal
-- statement:
--   Fix $0\le\underline\xi<\mu$. Under negative selection, let $q^*$ be the allocation combining the uniform subsidy $\underline\xi$ with the corresponding floor from the problem having no upper support bound. There are real functions recording, for every $\overline\xi\ge\mu$, the optimal bounded-support worst-case welfare (the supremum over implementable allocations) and the worst-case welfare of $q^*$, and their difference converges to zero as $\overline\xi\to+\infty$.
--
--   Differences from the source:
--   - encoding: The optimal worst-case welfare sup_{q implementable} W_ξ̄(q) and the delivered welfare W_ξ̄(q*) are named in the proof (PDF pp. 42–43). → Value functions are existentially quantified; for every ξ̄ ≥ μ the optimal value is pinned as the least upper bound of implementable worst-case values (no attainment asserted) and the delivered value as the greatest lower bound defining W_ξ̄(q*).; reason: This states the exact welfare-gap limit without junk values outside the valid support range.
--   - reading: "the corresponding quantity floor" (PDF p. 42), defined on PDF p. 41 as the floor of the unique solution of the problem with the upper support bound removed. → The floor is one for which q* = max{D(c−ξ̲,θ), q̲} is the unique robust optimum under negative selection with only the lower bound ξ̲.; reason: Constructs the object exactly as SA-2 does.
--   - encoding: Allocations agreeing F-almost everywhere are identified (PDF p. 9). → Implementable allocations are required to be F-a.e. measurable (AEMeasurable) rather than Borel measurable everywhere.; reason: The displayed allocations are built from model fields (demand, v) that are constrained only on Θ; a.e.-measurability matches the a.e. identification.
--   - encoding: M₊ and M₋ test against every bounded nondecreasing φ : Θ → ℝ (PDF p. 10). → The test functions are the bounded, measurable, coordinatewise nondecreasing φ on Θ.; reason: E_F[(m−μ)φ] presupposes measurability; every bounded nondecreasing φ is F-a.e. equal to a Borel nondecreasing one (F has a density), so the sets coincide.
-- source:
--   arXiv:2603.15832v2, Proposition A.1, Supplemental Appendix p. SA-3, PDF p. 42

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

open Filter Topology

namespace RobustRegulation

/-- Kang (2026), Proposition A.1, Supplemental Appendix p. SA-3 (PDF p. 42). -/
theorem proposition_A_1 (M : MainModel) (μ ξlower : ℝ) (hμ : 0 < μ)
    (hlower : 0 ≤ ξlower) (hlower_lt_mean : ξlower < μ) :
    ∃ (floor : ℝ) (qstar : ReducedAllocation M) (optimal delivered : ℝ → ℝ),
      floor ∈ Set.Icc (0 : ℝ) M.A ∧
      (∀ θ ∈ M.env.Θ, qstar θ = max (M.demand (M.c - ξlower) θ) floor) ∧
      FloorPriceImplements M (M.c - ξlower) floor qstar ∧
      UniquelyLowerBoundRobustlyOptimal M μ .negative ξlower qstar ∧
      (∀ ξupper, μ ≤ ξupper →
        BoundedOptimalValue M μ .negative ξlower ξupper (optimal ξupper) ∧
        IsBoundedWorstCaseValue M μ .negative ξlower ξupper qstar (delivered ξupper)) ∧
      Tendsto (fun ξupper => optimal ξupper - delivered ξupper) atTop (nhds 0) := by sorry

end RobustRegulation
