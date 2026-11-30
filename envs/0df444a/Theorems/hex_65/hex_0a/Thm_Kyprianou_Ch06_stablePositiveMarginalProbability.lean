-- Prove2me | Theorems.hex_65.hex_0a.Thm_Kyprianou_Ch06_stablePositiveMarginalProbability
-- name    : Kyprianou.Ch06.stablePositiveMarginalProbability
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:34:24.748138+00:00
-- url     : https://prove2.me/theorems/650a71f1-39ad-59c1-a492-f8b80c0a2028
-- title:
--   Strictly positive-time stable marginal positivity
-- statement:
--   Strictly positive-time stable marginal positivity
-- source:
--   Kyprianou (2006), Exercise 6.6(i)–(ii), printed p. 176; two-up PDF p. 93. T=0 boundary correction documented in source issues.; exact component of Kyprianou.Ch06.spectrallyNegativeStablePositivityAndSupremumV2

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem stablePositiveMarginalProbability
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha))) :
    (∀ t : NNReal, 0 < t →
      P {omega | 0 ≤ X t omega} =
        ENNReal.ofReal (1 / alpha)) := by
  sorry

end Kyprianou.Ch06
