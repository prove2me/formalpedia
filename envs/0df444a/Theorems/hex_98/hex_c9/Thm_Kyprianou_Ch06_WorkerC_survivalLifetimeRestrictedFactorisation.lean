-- Prove2me | Theorems.hex_98.hex_c9.Thm_Kyprianou_Ch06_WorkerC_survivalLifetimeRestrictedFactorisation
-- name    : Kyprianou.Ch06.WorkerC.survivalLifetimeRestrictedFactorisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:26:06.025034+00:00
-- url     : https://prove2.me/theorems/98c91700-860e-5185-b2fe-b42a213bdb47
-- title:
--   Restricted lifetime law factors from surviving past
-- statement:
--   If survival tails regenerate after each deterministic horizon, then the entire lifetime measure restricted to survival and any event in the horizon information factors into the survival-conditioned probability of that event times the restricted lifetime measure.
-- source:
--   Kyprianou Chapter 6 Worker C: killed ladder representation

import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.ENNReal.Inv
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The lifetime law beyond a horizon factors from every event in the
surviving past. Tail regeneration determines the entire restricted law. -/

theorem Kyprianou.Ch06.WorkerC.survivalLifetimeRestrictedFactorisation {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hFm : ∀ t, F t ≤ m)
    (T : Omega → NNReal) (hT : Measurable T)
    (hPos : ∀ t : NNReal, P {w | t < T w} ≠ 0)
    (hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D →
      P (D ∩ {w | t < T w}) = P (D ∩ {w | s < T w}) * P {w | t-s < T w})
    (H : NNReal) (D : Set Omega) (hD : @MeasurableSet Omega (F H) D) :
    (P.restrict (D ∩ {w | H < T w})).map T =
      ((P {w | H < T w})⁻¹ * P (D ∩ {w | H < T w})) •
        (P.restrict {w | H < T w}).map T := by
  sorry
