-- Prove2me | Theorems.hex_b4.hex_c7.Thm_Kyprianou_Ch06_Bridges_optionalMarkedDiracMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.optionalMarkedDiracMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:03:09.079174+00:00
-- url     : https://prove2.me/theorems/b4c7eb94-8dc5-47dc-b016-b807a4e57626
-- title:
--   Measurable optional marked point measure
-- statement:
--   Encode the optional mark as a disjoint sum and distribute the label over that sum. Dirac is measurable on the present-mark branch, and the absent-mark branch is constant zero.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A measurable optional excursion mark and measurable label define a
measurable measure-valued map, with the missing mark mapped to zero. -/
theorem Kyprianou.Ch06.Bridges.optionalMarkedDiracMeasurableV2 {Omega : Type} [MeasurableSpace Omega]
    (s : Omega → NNReal) (hs : Measurable s)
    (m : Omega → Option ExcursionMarkV2) (hm : Measurable m)
    (B : Set Omega) [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    Measurable (fun w => if w ∈ B then
      match m w with
      | some z => Measure.dirac (s w,z)
      | none => (0 : Measure (NNReal × ExcursionMarkV2))
      else 0) := by
  sorry
