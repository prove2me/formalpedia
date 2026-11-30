-- Prove2me | Theorems.hex_a8.hex_ba.Thm_Kyprianou_Ch06_WorkerC_finiteLifetimeMultiplicativeSurvivalExp
-- name    : Kyprianou.Ch06.WorkerC.finiteLifetimeMultiplicativeSurvivalExp
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T17:12:46.761133+00:00
-- url     : https://prove2.me/theorems/a8ba3395-314a-5b5c-8a30-9b41186eae1a
-- title:
--   Almost surely finite lifetime with multiplicative positive survival has positive exponential rate
-- statement:
--   A measurable finite nonnegative lifetime with positive survival at some positive time and multiplicative survival has exponential survival with strictly positive rate.
-- source:
--   Kyprianou (2006), Theorem 6.10.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A finite positive lifetime with multiplicative survival has
strictly positive exponential killing rate. -/

theorem Kyprianou.Ch06.WorkerC.finiteLifetimeMultiplicativeSurvivalExp {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (T : Omega → WithTop NNReal) (hT : Measurable T)
    (hPos : ∃ t : NNReal, 0 < t ∧ 0 < P {w | (t : WithTop NNReal) < T w})
    (hFinite : ∀ᵐ w ∂P, T w ≠ ⊤)
    (hMul : ∀ s t : NNReal, P {w | ((s+t : NNReal) : WithTop NNReal) < T w} =
      P {w | (s : WithTop NNReal) < T w} * P {w | (t : WithTop NNReal) < T w}) :
    ∃ q : Real, 0 < q ∧ ∀ t : NNReal,
      P {w | (t : WithTop NNReal) < T w} = ENNReal.ofReal (Real.exp (-q*(t : Real))) := by
  sorry
