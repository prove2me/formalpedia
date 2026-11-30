-- Prove2me | Theorems.hex_bb.hex_a4.Thm_Kyprianou_Ch06_pairClockEventIndependenceOfRectanglesV1
-- name    : Kyprianou.Ch06.pairClockEventIndependenceOfRectanglesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:13:39.806561+00:00
-- url     : https://prove2.me/theorems/bba43624-3aee-59a3-8742-0b180c6ebb61
-- title:
--   Upper-rectangle independence extends to all Borel clock-pair events
-- statement:
--   If a measurable event is independent of all upper rectangles of an almost surely measurable pair of extended nonnegative clocks, it is independent of every Borel event of the pair.
-- source:
--   Supporting lemma for Kyprianou (2006), Lemma 6.18, pp. 160–161.

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Theorems.hex_ae.hex_61.Thm_Kyprianou_Ch06_competingClockUpperRectangleMeasureExt

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Extend upper-rectangle independence of an event to every Borel set of clock pairs. -/
theorem Kyprianou.Ch06.pairClockEventIndependenceOfRectanglesV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f g : Omega → WithTop NNReal) (D : Set Omega)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hD : MeasurableSet D)
    (h : ∀ S T : Set (WithTop NNReal),
      (S = univ ∨ ∃ s : WithTop NNReal, S = Ioi s) →
      (T = univ ∨ ∃ t : WithTop NNReal, T = Ioi t) →
      P ({w | f w ∈ S ∧ g w ∈ T} ∩ D) =
        P {w | f w ∈ S ∧ g w ∈ T} * P D) :
    ∀ U : Set (WithTop NNReal × WithTop NNReal), MeasurableSet U →
      P ({w | (f w, g w) ∈ U} ∩ D) =
        P {w | (f w, g w) ∈ U} * P D := by sorry
