-- Prove2me | Theorems.hex_da.hex_f4.Thm_ScreeningTollsDamages_example_1
-- name    : ScreeningTollsDamages.example_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:04.100787+00:00
-- url     : https://prove2.me/theorems/daf41cc9-f93d-5e24-840c-ce6ce7efd68f
-- title:
--   Example 1 — for the three-region density and small $\varepsilon$, toll-only mechanisms are not optimal
-- statement:
--   Let $\gamma = 0$, $f$ the density of Example 1 and $s_A = 2/3 - \varepsilon$, $s_B = 1/3 + \varepsilon$. There is $\varepsilon_0 > 0$ such that for every $\varepsilon \in (0, \varepsilon_0)$ some feasible mechanism has strictly larger welfare than every feasible mechanism that uses only tolls (no damages); in particular no toll-only mechanism is optimal.
--
--   Differences from the source:
--   - generalization: a mechanism using only tolls is not optimal → some feasible mechanism has a strictly larger objective than every feasible mechanism that does not use damages; reason: this implies that every optimal mechanism (if one exists) uses damages without presupposing that an optimum exists; it is what the proof (D.1) establishes: a damaged mechanism strictly improves on the market-clearing toll mechanism, the best undamaged one
--   - encoding: for ε > 0 sufficiently small → ∃ ε₀ > 0, ∀ ε ∈ (0, ε₀); reason: standard reading
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Example 1, pp. 12-13 (verified in Appendix D.1, pp. 55-56)

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_e8.hex_5b.Def_ScreeningTollsDamages_example1Density

namespace ScreeningTollsDamages

open Mechanism

/-- **Example 1** (arXiv:2508.04456v6, Example 1, pp. 12-13; verified in Appendix D.1). Suppose
the designer cares only about welfare, `γ = 0`; consider the density
`f(a, b) = ε · 2/(1/2 − ε)²` if `b − a ≥ 1/2 + ε`, `(1/3) · 2/(ε − ε²)` if `b − a ∈ [1/2, 1/2 + ε)`,
`(8/7)(2/3 − ε)` if `b − a < 1/2`, and supplies `s_A = 2/3 − ε`, `s_B = 1/3 + ε`. For `ε > 0`
sufficiently small, a mechanism using only tolls is not optimal.

**Formalization Note** "A mechanism using only tolls is not optimal" is stated as in the proof
(D.1): some feasible mechanism has strictly larger welfare than every feasible mechanism without
damages. -/
theorem example_1 : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    DamagesOptimal (typeSquare 1) (densityMeasure 1 (example1Density ε)) (2 / 3 - ε) (1 / 3 + ε)
      (fun _ => 1) 0 := by sorry

end ScreeningTollsDamages
