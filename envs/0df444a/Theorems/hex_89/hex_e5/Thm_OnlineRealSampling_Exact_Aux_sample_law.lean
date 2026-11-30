-- Prove2me | Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law
-- name    : OnlineRealSampling.Exact.Aux.sample_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:55.611132+00:00
-- url     : https://prove2.me/theorems/89e54c0b-468a-546c-8c37-dd17abf80b23
-- title:
--   Sample halts almost surely and outputs X ∼ F
-- statement:
--   Let $F$ be a CDF with a valid oracle, $M\ge1$, and let $Z$ be uniform on $\{0,\dots,M-1\}$ independent of the fair bits. Then the call $\mathrm{Sample}(F,(Z,M),\Delta)$ halts almost surely, and for every $x\in\mathbb N$
--
--   $$\Pr[\text{Sample halts with } X=x]=f(x)=F(x)-F(x-1).$$
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Proposition 5.3, p. 9

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- `Sample` halts almost surely and its output has law `F`. -/
theorem sample_law (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M) :
    stepMeasure M {p | sampleOn w O.toOracleAccess M Δ p = none} = 0 ∧
      ∀ x : ℕ, stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) =
        ENNReal.ofReal (pmf O.F x) := by sorry
end OnlineRealSampling.Exact.Aux
