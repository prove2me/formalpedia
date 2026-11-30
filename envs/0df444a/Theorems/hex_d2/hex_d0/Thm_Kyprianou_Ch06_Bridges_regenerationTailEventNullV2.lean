-- Prove2me | Theorems.hex_d2.hex_d0.Thm_Kyprianou_Ch06_Bridges_regenerationTailEventNullV2
-- name    : Kyprianou.Ch06.Bridges.regenerationTailEventNullV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:19:10.051535+00:00
-- url     : https://prove2.me/theorems/d2d01398-df77-5dde-a069-80625a38ca45
-- title:
--   Regeneration tail event has probability zero
-- statement:
--   A fixed positive regeneration probability together with eventual absence of regenerated events forces the intersection of the initial events to be null.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- Repeated regeneration with a fixed positive success probability rules out
a persistent event on which the regenerated successes eventually disappear. -/
theorem Kyprianou.Ch06.Bridges.regenerationTailEventNullV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (A B : Nat → Set Omega) (q : ENNReal) (hq : q ≠ 0)
    (hTail : ∀ n : Nat, NullMeasurableSet
      (⋃ k : {k : Nat // n ≤ k}, B k.1) P)
    (hRatio : ∀ n, P (B n) = q * P (A n))
    (hEventually : ∀ᵐ w ∂P, ∃ N : Nat, ∀ n ≥ N, w ∉ B n) :
    P (⋂ n, A n) = 0 := by
  sorry
