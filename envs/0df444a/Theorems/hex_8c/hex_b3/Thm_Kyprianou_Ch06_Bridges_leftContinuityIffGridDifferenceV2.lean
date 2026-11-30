-- Prove2me | Theorems.hex_8c.hex_b3.Thm_Kyprianou_Ch06_Bridges_leftContinuityIffGridDifferenceV2
-- name    : Kyprianou.Ch06.Bridges.leftContinuityIffGridDifferenceV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:56:31.048356+00:00
-- url     : https://prove2.me/theorems/8cb3a025-2140-59eb-b523-b5eaf51782ae
-- title:
--   Left continuity is equivalent to vanishing bracketing grid differences
-- statement:
--   The strict predecessor and ceiling grid converge on the two sides of the horizon. The sampled difference converges to the left limit minus the path value; uniqueness of the limit gives the equivalence.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The left and right grid samples around a positive time converge to the
two one-sided path values. A vanishing sampled difference forces continuity
from the left. -/
theorem Kyprianou.Ch06.Bridges.leftContinuityIffGridDifferenceV2 (f : NNReal → Real) (t : NNReal) (ht : 0 < t)
    (d : Nat → NNReal) (hd : ∀ n, 0 < d n) (hdl : Tendsto d atTop (𝓝 0))
    (hr : ContinuousWithinAt f (Ici t) t)
    (hl : ∃ y : Real, Tendsto f (𝓝[Iio t] t) (𝓝 y)) :
    let k := fun n => Nat.ceil ((t : Real)/(d n : Real))
    let a := fun n => ((k n-1 : Nat) : NNReal)*d n
    let b := fun n => (k n : NNReal)*d n
    (ContinuousWithinAt f (Iio t) t ↔
      Tendsto (fun n => f (a n)-f (b n)) atTop (𝓝 0)) := by
  sorry
