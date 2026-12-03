-- Prove2me | Theorems.hex_a5.hex_6f.Thm_markedClockRestartTripleLawWithOvershootV8
-- name    : markedClockRestartTripleLawWithOvershootV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:36:47.415898+00:00
-- url     : https://prove2.me/theorems/a56fe491-1453-56ea-9be7-e777376c32de
-- title:
--   markedClockRestartTripleLawWithOvershootV8
-- statement:
--   Automatically extracted helper theorem markedClockRestartTripleLawWithOvershootV8 from oversized parent candidate c869cd3e2787c60ad07f46d9c51d713cf9148c11a62a2d320c325d40c7dd1aff.
-- source:
--   candidate-decomposition:f58e3dcc-817c-5f82-8c8d-e832657763f1:c869cd3e2787c60ad07f46d9c51d713cf9148c11a62a2d320c325d40c7dd1aff

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem markedClockRestartTripleLawWithOvershootV8
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hIrregular : IsIrregularFor P X 0 (Set.Ici (0 : Real))) :
    ∀ (s : NNReal) (A : Set (NNReal → ℝ × ℝ × NNReal)),
      MeasurableSet A →
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
        (fun t =>
          (X (((excursionInverseClockV2 L s w).untopD 0)+t) w -
            X ((excursionInverseClockV2 L s w).untopD 0) w, (0 : ℝ),
           L (((excursionInverseClockV2 L s w).untopD 0)+t) w-s)) ∈ A} =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w} *
        P {w | (fun t => (X t w, (0 : ℝ), L t w)) ∈ A} := by sorry
