-- Prove2me | Theorems.hex_7d.hex_cc.Thm_Kyprianou_Ch06_stableUnitTimePositivity
-- name    : Kyprianou.Ch06.stableUnitTimePositivity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:25:20.366298+00:00
-- url     : https://prove2.me/theorems/7dccd18a-8e9d-5bf4-9fe3-d5359c682dc5
-- title:
--   Spectrally negative stable unit-time positivity parameter
-- statement:
--   Spectrally negative stable unit-time positivity parameter
-- source:
--   Kyprianou (2006), Exercise 6.6, p.176 and solution p.332; stable scaling and positivity parameter.

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem stableUnitTimePositivity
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
    P {omega | 0 ≤ X 1 omega} = ENNReal.ofReal (1 / alpha) := by
  sorry
end Kyprianou.Ch06
