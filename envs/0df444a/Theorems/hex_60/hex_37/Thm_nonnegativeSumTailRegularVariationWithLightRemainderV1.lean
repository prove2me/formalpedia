-- Prove2me | Theorems.hex_60.hex_37.Thm_nonnegativeSumTailRegularVariationWithLightRemainderV1
-- name    : nonnegativeSumTailRegularVariationWithLightRemainderV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:18:45.032688+00:00
-- url     : https://prove2.me/theorems/60374573-26ee-5f86-b422-1817565da210
-- title:
--   Regularly varying sum tail with an exponential remainder
-- statement:
--   Adding an almost surely nonnegative variable with an exponentially bounded tail preserves the tail asymptotic and regular variation.
-- source:
--   Kyprianou Chapter 7, Lemma 7.15, marked regeneration

import Theorems.hex_8e.hex_8d.Thm_Kyprianou_Ch07_regularlyVaryingAtInfinity_of_tendsto_ratio_one
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open Filter Set
open scoped Topology
set_option autoImplicit false


open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal Topology

theorem nonnegativeSumTailRegularVariationWithLightRemainderV1
    {W : Type} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (X Y : W → Real) (R : Real → Real) (rho D b : Real) (hD : 0 ≤ D) (hb : 0 < b)
    (hY : ∀ᵐ w ∂ P, 0 ≤ Y w)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hRMon : ∀ x y : Real, 0 < x → x ≤ y → R y ≤ R x)
    (hA : Tendsto (fun x : Real => (P {w | x < X w}).toReal / R x) atTop (nhds (1 : Real)))
    (hB : ∀ x : Real, 0 < x → (P {w | x < Y w}).toReal ≤ D * Real.exp (-b*x)) :
    (Tendsto (fun x : Real => (P {w | x < X w + Y w}).toReal / R x) atTop (nhds (1 : Real))) ∧
      Kyprianou.Ch05.RegularlyVaryingAtInfinity (fun x : Real => (P {w | x < X w + Y w}).toReal) rho := by sorry
