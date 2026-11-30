-- Prove2me | Theorems.hex_be.hex_3c.Thm_Kyprianou_Ch06_Bridges_exponentialStrictGridGeometricV2
-- name    : Kyprianou.Ch06.Bridges.exponentialStrictGridGeometricV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:33:49.573695+00:00
-- url     : https://prove2.me/theorems/be3c166a-e263-5272-8f1c-47de6ab0dcb1
-- title:
--   Exponential clock discretisation gives a geometric horizon
-- statement:
--   For a positive exponential clock, the index of the immediately preceding regular grid point is ceil(e/d)-1. The event of index n is the right-closed interval (nd,(n+1)d] almost surely. Subtract the two survival probabilities to obtain the geometric law.
-- source:
--   Kyprianou (2006), Theorem 6.16 and Exercise 6.9

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The grid immediately preceding an independent exponential time has the
geometric distribution, using right-closed intervals to avoid boundary atoms. -/
theorem Kyprianou.Ch06.Bridges.exponentialStrictGridGeometricV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (e : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p) (d : NNReal) (hd : 0 < d)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real)))) :
    let G := fun w => Nat.ceil ((e w : Real) / (d : Real)) - 1
    Measurable G ∧ ∀ n : Nat, P {w | G w = n} =
      ENNReal.ofReal ((1 - Real.exp (-p * (d : Real))) *
        (Real.exp (-p * (d : Real))) ^ n) := by
  sorry
