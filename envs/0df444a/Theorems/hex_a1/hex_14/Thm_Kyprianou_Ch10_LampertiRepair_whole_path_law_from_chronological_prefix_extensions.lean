-- Prove2me | Theorems.hex_a1.hex_14.Thm_Kyprianou_Ch10_LampertiRepair_whole_path_law_from_chronological_prefix_extensions
-- name    : Kyprianou.Ch10.LampertiRepair.whole_path_law_from_chronological_prefix_extensions
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:49:17.982591+00:00
-- url     : https://prove2.me/theorems/a1145614-45ba-5c2b-801b-729e9e770cbc
-- title:
--   Chronological prefix extensions determine the whole path law
-- statement:
--   Induct on the largest time in each finite observation set, then apply projective uniqueness.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.Finset.Max

open MeasureTheory ProbabilityTheory Set Function
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.whole_path_law_from_chronological_prefix_extensions {Ω ξ I E : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [LinearOrder I] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : I → Ω → E) (Z : I → ξ → E)
    (hYm : ∀ t, Measurable (Y t)) (hZm : ∀ t, Measurable (Z t))
    (hOne : ∀ a : I, P.map (Y a) = Q.map (Z a))
    (hStep : ∀ (a : I) (S : Finset I), S.Nonempty → (∀ b ∈ S, b < a) →
      P.map (fun w (i : S) => Y i.1 w) = Q.map (fun w (i : S) => Z i.1 w) →
      P.map (fun w => ((fun i : S => Y i.1 w),Y a w)) =
        Q.map (fun w => ((fun i : S => Z i.1 w),Z a w))) :
    P.map (fun w t => Y t w) = Q.map (fun w t => Z t w) := by sorry
