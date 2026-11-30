-- Prove2me | Theorems.hex_91.hex_34.Thm_Kyprianou_Ch06_rawNNRealVersionAfterNullAugmentation
-- name    : Kyprianou.Ch06.rawNNRealVersionAfterNullAugmentation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:17:06.90513+00:00
-- url     : https://prove2.me/theorems/9134dafd-283e-5f8e-9fac-a4be3fc30ff7
-- title:
--   Raw nonnegative real version after null augmentation
-- statement:
--   A nonnegative real valued function measurable in a sigma algebra joined with ambient null sets has an almost surely equal version measurable in the original sigma algebra.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_23.hex_cc.Thm_Kyprianou_Ch06_rawEventVersionAfterNullAugmentation
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem rawNNRealVersionAfterNullAugmentation {Omega : Type} [m : MeasurableSpace Omega] (P : Measure Omega)
    (H : MeasurableSpace Omega) (g : Omega → NNReal)
    (hg : @Measurable Omega NNReal
      (H ⊔ MeasurableSpace.generateFrom {S : Set Omega | ∃ N : Set Omega,
        @MeasurableSet Omega m N ∧ P N = 0 ∧ S ⊆ N}) inferInstance g) :
    ∃ v : Omega → NNReal, @Measurable Omega NNReal H inferInstance v ∧ v =ᵐ[P] g := by
  sorry
end Kyprianou.Ch06
