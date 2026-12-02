-- Prove2me | Theorems.hex_bd.hex_21.Thm_Kyprianou_Ch06_Bridges_zeroRateSurvivalV2
-- name    : Kyprianou.Ch06.Bridges.zeroRateSurvivalV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:17:16.09123+00:00
-- url     : https://prove2.me/theorems/bd21a488-f4dd-5603-8b22-c814fd953bf9
-- title:
--   Zero killing rate gives unit survival
-- statement:
--   If the exponential survival law holds with rate q=0, every finite local-time level is survived almost surely. Isolates the q=0 survival normalization needed for the stopped regenerative characterisation.
-- source:
--   Direct consequence of hSurv in Kyprianou.Ch06.Bridges.stoppedRegenerativeExcursionMeasureCharacterisationV2 (bb6645a7); supports the q=0 unkilled PRM branch of Theorem 6.15.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory
set_option autoImplicit false
open scoped NNReal ENNReal

namespace Kyprianou.Ch06.Bridges

theorem zeroRateSurvivalV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (q : Real)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q * (s : Real))))
    (hq0 : q = 0) (s : NNReal) :
    P {w | (s : WithTop NNReal) < life w} = 1 := by sorry

end Kyprianou.Ch06.Bridges
