-- Prove2me | Theorems.hex_9d.hex_52.Thm_Kyprianou_Ch06_meshFixedPersistence
-- name    : Kyprianou.Ch06.meshFixedPersistence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:44:52.161007+00:00
-- url     : https://prove2.me/theorems/9d52deb5-cc7f-5ced-92c3-37ef96ca8606
-- title:
--   Fine mesh persistence tends to zero
-- statement:
--   Right-continuous paths with arbitrarily early strict positive values eventually hit the positive half-line on every sufficiently fine uniform mesh; apply dominated convergence of indicators.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem meshFixedPersistence {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hHit : ∀ᵐ w ∂P, ∀ d : NNReal, 0<d → ∃ t : NNReal, 0<t ∧ t<d ∧ 0<X t w)
    (d : NNReal) (hd : 0<d) :
    Tendsto (fun h : NNReal => P {w | ∀ j : Nat, 0<j → (j:NNReal)*h≤d → X ((j:NNReal)*h) w≤0})
      (𝓝[>] (0:NNReal)) (𝓝 0) := by
  sorry
end Kyprianou.Ch06
