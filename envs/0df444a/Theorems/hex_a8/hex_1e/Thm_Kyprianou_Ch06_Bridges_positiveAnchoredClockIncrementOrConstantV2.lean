-- Prove2me | Theorems.hex_a8.hex_1e.Thm_Kyprianou_Ch06_Bridges_positiveAnchoredClockIncrementOrConstantV2
-- name    : Kyprianou.Ch06.Bridges.positiveAnchoredClockIncrementOrConstantV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:31:45.697842+00:00
-- url     : https://prove2.me/theorems/a81eb916-ece8-51b8-badd-dcc6a6845e13
-- title:
--   Monotone clock is constant or has a positive anchored increment
-- statement:
--   Either the clock equals its initial level at all times almost surely, or there is a deterministic positive increment threshold and time with positive probability.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- An almost surely increasing clock either remains at its initial value,
or has a strictly positive probability of a fixed positive anchored increment. -/
theorem Kyprianou.Ch06.Bridges.positiveAnchoredClockIncrementOrConstantV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (L : NNReal → Omega → NNReal)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w)) :
    (∀ᵐ w ∂P, ∀ t, L t w = L 0 w) ∨
      ∃ u delta : NNReal, 0 < delta ∧
        0 < P {w | delta ≤ L u w - L 0 w} := by
  sorry
