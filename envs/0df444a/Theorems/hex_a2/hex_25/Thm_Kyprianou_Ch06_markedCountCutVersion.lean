-- Prove2me | Theorems.hex_a2.hex_25.Thm_Kyprianou_Ch06_markedCountCutVersion
-- name    : Kyprianou.Ch06.markedCountCutVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:43:41.11108+00:00
-- url     : https://prove2.me/theorems/a2257c5d-dcff-482f-9205-718bbbaaa7d7
-- title:
--   Observable versions of marked contact count cuts
-- statement:
--   For a locally finite contact set with strictly positive marks and an adapted marked clock, each deterministic contact count threshold admits an almost surely equal event measurable at that time, without filtration completeness.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_a7.hex_c8.Thm_Kyprianou_Ch06_WorkerC_markedClockSampleCountThreshold
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Countable.Defs
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

namespace Kyprianou.Ch06
theorem markedCountCutVersion {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F)
    (C : Omega → Set NNReal) (M : Nat → Omega → NNReal)
    (L : NNReal → Omega → NNReal)
    (hL : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hGood : ∀ᵐ w ∂P, (∀ i, 0 < M i w) ∧
      ∀ t, (C w ∩ Ioc 0 t).Finite ∧
        L t w = ∑ i ∈ Finset.range ((C w ∩ Ioc 0 t).ncard+1), M i w) :
    ∀ (T : NNReal) (k : Nat), ∃ E : Set Omega, @MeasurableSet Omega (F T) E ∧
      {w | k ≤ (C w ∩ Ioc 0 T).ncard} =ᵐ[P] E := by
  sorry
end Kyprianou.Ch06
