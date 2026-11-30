-- Prove2me | Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
-- name    : Kyprianou.Ch06.WorkerC.inverseClockStopVersionWithoutCompleteness
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:00:51.156006+00:00
-- url     : https://prove2.me/theorems/89e9d17b-4c40-4d9e-938c-b1cdf8da371e
-- title:
--   Joint measurable inverse stopping-time version in a right-continuous filtration
-- statement:
--   For an adapted nonnegative clock in a right-continuous filtration, a jointly measurable strict inverse version is a stopping time at every level, and agrees with the actual inverse on each monotone path. Completeness of the filtration is unnecessary.
-- source:
--   Kyprianou Chapter 6, local time stopping times

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A countable dense-time inverse is a stopping-time version of the strict
inverse even when the right-continuous filtration is not complete. -/

theorem Kyprianou.Ch06.WorkerC.inverseClockStopVersionWithoutCompleteness {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (hRC : IsRightContinuousFiltration F)
    (L : NNReal → Omega → NNReal)
    (hL : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t)) :
    ∃ G : NNReal × Omega → WithTop NNReal, Measurable G ∧
      (∀ r, IsStopTime F (fun w => G (r,w))) ∧
      ∀ w, Monotone (fun t => L t w) → ∀ r, G (r,w) = inverseLocalTime L r w := by
  sorry
