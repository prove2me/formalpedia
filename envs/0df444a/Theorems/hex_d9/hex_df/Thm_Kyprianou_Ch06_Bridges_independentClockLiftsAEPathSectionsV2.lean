-- Prove2me | Theorems.hex_d9.hex_df.Thm_Kyprianou_Ch06_Bridges_independentClockLiftsAEPathSectionsV2
-- name    : Kyprianou.Ch06.Bridges.independentClockLiftsAEPathSectionsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:26:04.816022+00:00
-- url     : https://prove2.me/theorems/d9df433b-7bd6-5cd0-85b2-4207c81c8768
-- title:
--   Independent clock lifts almost sure measurable path sections
-- statement:
--   The full path and independent clock have product joint law by finite-cylinder independence. Fubini on the measurable complement gives zero probability because every fixed-time section is null.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A measurable path event holding almost surely at each deterministic
time also holds at an independent random time. -/
theorem Kyprianou.Ch06.Bridges.independentClockLiftsAEPathSectionsV2 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (e : Omega → NNReal) (hX : ∀ t, Measurable (X t)) (he : Measurable e)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (A : Set (NNReal × (NNReal → Real))) (hA : MeasurableSet A)
    (hfixed : ∀ t, ∀ᵐ w ∂P, (t,fun s => X s w) ∈ A) :
    ∀ᵐ w ∂P, (e w,fun s => X s w) ∈ A := by
  sorry
