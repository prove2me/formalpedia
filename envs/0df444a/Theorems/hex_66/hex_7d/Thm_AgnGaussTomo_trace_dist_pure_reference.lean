-- Prove2me | Theorems.hex_66.hex_7d.Thm_AgnGaussTomo_trace_dist_pure_reference
-- name    : AgnGaussTomo.trace_dist_pure_reference
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:49:03.455451+00:00
-- url     : https://prove2.me/theorems/667d0dca-47e5-5670-847b-c74248e4cead
-- title:
--   Trace distance to a pure reference is bounded by square-root infidelity on a countable basis
-- statement:
--   For any mixed density operator on a Hilbert space with countable basis and any unit vector v, the trace distance from the state to the projector onto v is bounded by the square root of one minus its expectation in v. The trace norm and the fidelity are given by their Fock coefficient formulas.
-- source:
--   Fuchs and van de Graaf, IEEE Transactions on Information Theory 45 (1999), 1216–1227. Pure-reference upper bound, used in Arulandu, Chen, Chen, Li, and Ma, Finding Gaussian Structure in Bosonic States, Proposition 3.15 and Theorem 3.8.

import Mathlib
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.RealRegisters (Hilbert)
open BosonicLearn
open scoped ENNReal

namespace AgnGaussTomo

theorem trace_dist_pure_reference {I : Type} [Countable I] (ρ : State I)
    (v : Hilbert I) (hv : ‖v‖=1) :
    traceDist ρ.coefficients (rankOne v) ≤ ENNReal.ofReal (Real.sqrt
      (1 - (∑' i, ∑' j, ρ.coefficients i j * rankOne v j i).re)) := by sorry

end AgnGaussTomo
