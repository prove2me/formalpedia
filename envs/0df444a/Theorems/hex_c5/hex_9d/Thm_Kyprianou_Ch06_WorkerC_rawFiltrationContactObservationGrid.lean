-- Prove2me | Theorems.hex_c5.hex_9d.Thm_Kyprianou_Ch06_WorkerC_rawFiltrationContactObservationGrid
-- name    : Kyprianou.Ch06.WorkerC.rawFiltrationContactObservationGrid
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:11:38.318815+00:00
-- url     : https://prove2.me/theorems/c59de16e-a965-41ee-b248-771a6ef42717
-- title:
--   Countable contact observation grid in the original filtration
-- statement:
--   For a continuous maximum local-time clock and a sigma-finite nonatomic time measure, there is a countable deterministic observation grid and a jointly measurable adapted detector. Almost surely all selected observations are exact contacts and every positive-measure contact section in a specified countable family of measurable windows contains a selected contact observation. The original filtration need not be complete or right-continuous.
-- source:
--   Kyprianou Chapter 6, occupation and local-time regeneration

import Theorems.hex_b2.hex_7f.Thm_Kyprianou_Ch06_WorkerC_clockLeftContactDetector
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_e3.hex_43.Thm_Kyprianou_Ch06_WorkerC_countableObservationPositiveSections
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A countable deterministic observation grid for positive occupation, with
adapted contact events in the original filtration and exact contacts a.s. -/

theorem Kyprianou.Ch06.WorkerC.rawFiltrationContactObservationGrid {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (mu : Measure NNReal) [SFinite mu] [NullSingletonClass mu]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (J : Nat → Set NNReal) (hJ : ∀ n, MeasurableSet (J n)) :
    ∃ (C : Set (NNReal × Omega)) (D : Set NNReal),
      MeasurableSet C ∧ D.Countable ∧
      (∀ t, @MeasurableSet Omega (F t) {w | (t,w) ∈ C}) ∧
      ∀ᵐ w ∂P, (∀ t ∈ D, (t,w) ∈ C ↔ t ∈ MaximumContactTimes X w) ∧
        ∀ n, 0 < mu (MaximumContactTimes X w ∩ J n) →
          ∃ t ∈ D, t ∈ J n ∧ (t,w) ∈ C := by
  sorry
