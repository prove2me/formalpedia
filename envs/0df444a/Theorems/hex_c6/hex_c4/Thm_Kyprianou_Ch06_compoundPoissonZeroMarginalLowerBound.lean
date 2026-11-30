-- Prove2me | Theorems.hex_c6.hex_c4.Thm_Kyprianou_Ch06_compoundPoissonZeroMarginalLowerBound
-- name    : Kyprianou.Ch06.compoundPoissonZeroMarginalLowerBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:47:47.24348+00:00
-- url     : https://prove2.me/theorems/c6c4f65d-ca1e-5df0-8ff6-42591b904ddb
-- title:
--   Compound Poisson zero marginal bound
-- statement:
--   The zero marginal mass of a compound Poisson process is bounded below by the probability of no events, including the identically zero process.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter Kyprianou.Ch06 ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem compoundPoissonZeroMarginalLowerBound {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hCP : IsCompoundPoissonProcess P X) :
    ∃ r : NNReal, ∀ t : NNReal,
      ENNReal.ofReal (Real.exp (-(r:Real)*(t:Real))) ≤ P {w | X t w=0} := by
  sorry
end Kyprianou.Ch06
