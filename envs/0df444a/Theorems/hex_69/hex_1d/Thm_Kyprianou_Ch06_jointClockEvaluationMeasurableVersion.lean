-- Prove2me | Theorems.hex_69.hex_1d.Thm_Kyprianou_Ch06_jointClockEvaluationMeasurableVersion
-- name    : Kyprianou.Ch06.jointClockEvaluationMeasurableVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:59:53.913108+00:00
-- url     : https://prove2.me/theorems/691df5db-d6b4-5ebf-92a1-4135747146d3
-- title:
--   Measurable version of independent random-time evaluation
-- statement:
--   Under a product probability law, coordinatewise almost-sure right continuity and measurable marginals yield an almost-surely equal measurable version of joint time evaluation by the limit of measurable countable grids.
-- source:
--   Kyprianou (2006), Lemma 6.17

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter
open scoped NNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem jointClockEvaluationMeasurableVersion {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure NNReal) [IsProbabilityMeasure Q]
    (d : Nat) (X : NNReal → Omega → (Fin d → Real))
    (hX : ∀ t, Measurable (X t))
    (hRC : ∀ᵐ w ∂P, ∀ i t, ContinuousWithinAt
      (fun s => X s w i) (Set.Ici t) t)
    (idx : Nat → NNReal → Nat) (grid : Nat → Nat → NNReal)
    (hi : ∀ k, Measurable (idx k))
    (hg : ∀ t, Tendsto (fun k => grid k (idx k t)) atTop (𝓝[Set.Ici t] t)) :
    ∃ F : NNReal × Omega → (Fin d → Real), Measurable F ∧
      ∀ᵐ z ∂Q.prod P, F z = X z.1 z.2 := by
  sorry
end Kyprianou.Ch06
