-- Prove2me | Theorems.hex_87.hex_65.Thm_SmoothedPlanted_FFK_additive_lifted_rounding
-- name    : SmoothedPlanted.FFK.additive_lifted_rounding
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-18T06:57:27.332005+00:00
-- url     : https://prove2.me/theorems/876589cc-8255-58bc-80cb-5c247f96a3a1
-- title:
--   Polynomial-time rounding of an additive-one lifted SDP solution
-- statement:
--   For every fixed nonempty alphabet, construct a deterministic polynomial-time TM2 algorithm on the encoded recovery inputs that always returns n bits. For 1 ≤ k ≤ n and input budget B, the returned set must be the half-threshold rounding of some feasible lifted Gram matrix for the full incompatibility graph at budget B+1, with objective at most one below the optimum at that same budget. Only the bits are output. The witness need not be an exact optimizer. There are no distributional or planting assumptions.
-- source:
--   Derived algorithmic subproblem for Kothari, Louis, Paul and Raghavendra, Recovering Planted Subgraphs in Smoothed Models, Theorem 15. The unit budget enlargement and additive approximation are specific to this reduction.

import Definitions.hex_17.hex_08.Def_SmoothedPlanted_FFK_SuccessEvent
import Definitions.hex_a6.hex_8c.Def_SmoothedPlanted_FFK_Incompatibility

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace SmoothedPlanted.FFK

theorem additive_lifted_rounding (q : ℕ) (hq : 1 ≤ q) :
    ∃ alg : RecoveryInput q → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput id alg) ∧
      (∀ x, (alg x).length = x.n) ∧
      ∀ x : RecoveryInput q, 1 ≤ x.k → x.k ≤ x.n →
        ∃ M : Gram (Fin x.n × Fin q),
          liftedFeasible (incompatibility x.labels) x.k ((x.budget : ℝ) + 1) M ∧
          theta (incompatibility x.labels) x.k ((x.budget : ℝ) + 1) ≤ mass M + 1 ∧
          outputSet x.n (alg x) = roundedSet M := by sorry

end SmoothedPlanted.FFK
