-- Prove2me | Theorems.hex_7c.hex_85.Thm_Kyprianou_Ch10_Exercise102Repair_whole_upper_killed_occupation_of_bounded_windows
-- name    : Kyprianou.Ch10.Exercise102Repair.whole_upper_killed_occupation_of_bounded_windows
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:44:17.636086+00:00
-- url     : https://prove2.me/theorems/7c8539b8-b658-58f1-84e8-91d3683693d3
-- title:
--   Bounded occupation identities imply the full killed potential
-- statement:
--   Exhaust the nonnegative spatial half-line by compact intervals, using strict killing to exclude negative positions.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch10

theorem Kyprianou.Ch10.Exercise102Repair.whole_upper_killed_occupation_of_bounded_windows
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Levy.PositiveJumpPaths Ω)
    (hj : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (hτ : Measurable (Levy.firstStrictNegative X.path))
    (f : ℝ → Mass) (B : Set ℝ) (hB : MeasurableSet B)
    (hWin : ∀ R : ℝ, 0 ≤ R →
      (∫⁻ t : Time, P {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧
        X.path t w ∈ B ∩ Icc (0 : ℝ) R} ∂positiveTimeLebesgue) =
      ∫⁻ y in B ∩ Icc (0 : ℝ) R, f y) :
    (∫⁻ t : Time, P {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧
      X.path t w ∈ B} ∂positiveTimeLebesgue) =
    ∫⁻ y in B ∩ Ici (0 : ℝ), f y := by sorry
