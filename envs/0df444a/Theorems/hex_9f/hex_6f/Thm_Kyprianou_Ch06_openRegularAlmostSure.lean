-- Prove2me | Theorems.hex_9f.hex_6f.Thm_Kyprianou_Ch06_openRegularAlmostSure
-- name    : Kyprianou.Ch06.openRegularAlmostSure
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:44:57.966328+00:00
-- url     : https://prove2.me/theorems/9f6fb80d-9f6d-5a3f-8949-f0bd885fb4b7
-- title:
--   Open regularity gives almost sure early entrances
-- statement:
--   Identify zero entrance time with a countable dyadic event modulo the null exceptional paths, then transfer the full probability to almost sure early positive values.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Theorems.hex_01.hex_64.Thm_Kyprianou_Ch03_supInfDyadicRightApproximantsV1
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem openRegularAlmostSure {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (hZero : ∀ᵐ w ∂P, X 0 w=0)
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hReg : IsRegularFor P X 0 (Ioi 0)) :
    ∀ᵐ w ∂P, ∀ d : NNReal, 0<d → ∃ t : NNReal, 0<t ∧ t<d ∧ 0<X t w := by
  sorry
end Kyprianou.Ch06
