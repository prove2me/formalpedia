-- Prove2me | Theorems.hex_7c.hex_88.Thm_RobustRegulation_theorem_1_prime
-- name    : RobustRegulation.theorem_1_prime
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:12.74351+00:00
-- url     : https://prove2.me/theorems/7c88fabd-5eff-55f4-9515-68055a6c6e72
-- title:
--   Theorem 1’ — the unique unknown-selection optimum is a quantity ceiling
-- statement:
--   In the negative-externality version of the main model with $\mu>0$, there is a ceiling $\overline q\in[0,A]$ such that the unique robustly optimal allocation under unknown selection, modulo $F$-null sets, is
--   $$q_0^*(\theta)=\min\{D(c,\theta),\overline q\}.$$
--   Optimality is against the whole implementable policy class.
--
--   Differences from the source:
--   - encoding: The source displays the max–min problem and uses the demand symbol D. → Infima are represented by greatest-lower-bound predicates and demand is constrained to be the unique linear-price maximizer.; reason: This avoids total-function default values while denoting the same mathematical objects.
--   - encoding: Allocations agreeing F-almost everywhere are identified (PDF p. 9). → Implementable allocations are required to be F-a.e. measurable (AEMeasurable) rather than Borel measurable everywhere.; reason: The displayed allocations are built from model fields (demand, v) that are constrained only on Θ; a.e.-measurability matches the a.e. identification.
-- source:
--   arXiv:2603.15832v2, Theorem 1’, printed p. 18, PDF p. 19

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

namespace RobustRegulation

/-- Kang (2026), Theorem 1', printed p. 18 (PDF p. 19). -/
theorem theorem_1_prime (M : MainModel) (μ : ℝ) (hμ : 0 < μ) :
    ∃ ceiling : ℝ, ceiling ∈ Set.Icc (0 : ℝ) M.A ∧
      let q0 : ReducedAllocation M := fun θ => min (M.demand M.c θ) ceiling
      UniquelyRobustlyOptimal M μ .negative .unknown q0 := by sorry

end RobustRegulation
