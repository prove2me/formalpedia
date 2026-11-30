-- Prove2me | Theorems.hex_8e.hex_92.Thm_Kyprianou_Ch06_rawNonnegativeValueVersionAfterNullAugmentation
-- name    : Kyprianou.Ch06.rawNonnegativeValueVersionAfterNullAugmentation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:45:19.18529+00:00
-- url     : https://prove2.me/theorems/8e9227c1-40a0-589a-bbf0-2fa8b27bad9d
-- title:
--   Raw measurable nonnegative value after null augmentation
-- statement:
--   A nonnegative real random variable measurable in a sigma algebra augmented by ambient null sets admits an almost surely equal raw measurable version.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_23.hex_cc.Thm_Kyprianou_Ch06_rawEventVersionAfterNullAugmentation
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem rawNonnegativeValueVersionAfterNullAugmentation {Omega : Type} [m : MeasurableSpace Omega] (P : Measure Omega)
    (H : MeasurableSpace Omega) (g : Omega → NNReal)
    (hg : @Measurable Omega NNReal
      (H ⊔ MeasurableSpace.generateFrom {S : Set Omega | ∃ N : Set Omega,
        @MeasurableSet Omega m N ∧ P N = 0 ∧ S ⊆ N}) inferInstance g) :
    ∃ v : Omega → NNReal, @Measurable Omega NNReal H inferInstance v ∧ v =ᵐ[P] g := by
  sorry
end Kyprianou.Ch06
