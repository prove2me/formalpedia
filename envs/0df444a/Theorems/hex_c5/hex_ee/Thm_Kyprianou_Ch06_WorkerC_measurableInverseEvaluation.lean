-- Prove2me | Theorems.hex_c5.hex_ee.Thm_Kyprianou_Ch06_WorkerC_measurableInverseEvaluation
-- name    : Kyprianou.Ch06.WorkerC.measurableInverseEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:32:16.05782+00:00
-- url     : https://prove2.me/theorems/c5ee256c-4c1e-43ce-821c-479b3e97c063
-- title:
--   Measurable inverse clock and right-continuous path evaluation
-- statement:
--   For separately measurable paths and clock, construct a measurable pair that agrees with the inverse clock on monotone paths and with the path evaluated at the finite inverse on right-continuous paths.
-- source:
--   Kyprianou (2006), Chapter 6, measurable ladder observations; countable dense and dyadic approximations.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_ed.hex_a6.Thm_Kyprianou_Ch01_measurableDyadicCeilingRandomEvaluation
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.measurableInverseEvaluation {Ω : Type} [MeasurableSpace Ω]
    (A : NNReal → Ω → Real) (L : NNReal → Ω → NNReal)
    (hA : ∀ t, Measurable (A t)) (hL : ∀ t, Measurable (L t))
    (r : NNReal) :
    ∃ G : Ω → WithTop NNReal × Real, Measurable G ∧
      ∀ w, Monotone (fun t => L t w) →
        (∀ t, ContinuousWithinAt (fun u => A u w) (Ici t) t) →
        (G w).1 = inverseLocalTime L r w ∧
        (∀ u : NNReal, inverseLocalTime L r w = (u : WithTop NNReal) →
          (G w).2 = A u w) := by
  sorry
