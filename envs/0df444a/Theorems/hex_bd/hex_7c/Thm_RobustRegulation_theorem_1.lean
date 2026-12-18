-- Prove2me | Theorems.hex_bd.hex_7c.Thm_RobustRegulation_theorem_1
-- name    : RobustRegulation.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:13.504964+00:00
-- url     : https://prove2.me/theorems/bd7cac60-fde0-551c-90a3-0964bfa15544
-- title:
--   Theorem 1 — the unique unknown-selection optimum is a quantity floor
-- statement:
--   In the positive-externality main model, let $\mu>0$ be the known mean marginal external benefit. Under unknown selection there is a floor $\underline q\in[0,A]$ such that the unique robustly optimal allocation, modulo $F$-null sets, is
--   $$q_0^*(\theta)=\max\{D(c,\theta),\underline q\}.$$
--   Optimality is against every allocation implementable by the paper's common nonlinear-pricing/direct-mechanism class.
--
--   Differences from the source:
--   - encoding: The source displays the max–min problem and uses the demand symbol D. → Infima are represented by greatest-lower-bound predicates and demand is constrained to be the unique linear-price maximizer.; reason: This avoids total-function default values while denoting the same mathematical objects.
--   - encoding: Allocations agreeing F-almost everywhere are identified (PDF p. 9). → Implementable allocations are required to be F-a.e. measurable (AEMeasurable) rather than Borel measurable everywhere.; reason: The displayed allocations are built from model fields (demand, v) that are constrained only on Θ; a.e.-measurability matches the a.e. identification.
-- source:
--   arXiv:2603.15832v2, Theorem 1, printed p. 12, PDF p. 13

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

namespace RobustRegulation

/-- Kang (2026), Theorem 1, printed p. 12 (PDF p. 13). -/
theorem theorem_1 (M : MainModel) (μ : ℝ) (hμ : 0 < μ) :
    ∃ floor : ℝ, floor ∈ Set.Icc (0 : ℝ) M.A ∧
      let q0 : ReducedAllocation M := fun θ => max (M.demand M.c θ) floor
      UniquelyRobustlyOptimal M μ .positive .unknown q0 := by sorry

end RobustRegulation
