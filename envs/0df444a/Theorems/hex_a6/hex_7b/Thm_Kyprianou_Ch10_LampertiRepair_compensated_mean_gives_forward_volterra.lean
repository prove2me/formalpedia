-- Prove2me | Theorems.hex_a6.hex_7b.Thm_Kyprianou_Ch10_LampertiRepair_compensated_mean_gives_forward_volterra
-- name    : Kyprianou.Ch10.LampertiRepair.compensated_mean_gives_forward_volterra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:42:04.079743+00:00
-- url     : https://prove2.me/theorems/a67b5b47-9350-5549-8312-e69d1e459fed
-- title:
--   The compensated forward mean gives the Volterra integral equation
-- statement:
--   Bound the positive Laplace and generator kernels uniformly in the population, then use Fubini on the true original law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.compensated_mean_gives_forward_volterra {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Time → Ω → Mass) (hY : Measurable (fun z : Time × Ω => Y z.1 z.2))
    (u q : Time) (hq : 0 < (q : ℝ)) (ψ x : ℝ)
    (hMean : (∫ w, (expNegMass q (Y u w)).toReal - ψ *
      (∫ s in Ioc (0 : ℝ) (u : ℝ), (Y (Real.toNNReal s) w).toReal *
        (expNegMass q (Y (Real.toNNReal s) w)).toReal) ∂P) =
      Real.exp (-((q : ℝ)*x))) :
    (∫ w, (expNegMass q (Y u w)).toReal ∂P) =
      Real.exp (-((q : ℝ)*x)) + ψ *
        (∫ s in Ioc (0 : ℝ) (u : ℝ), ∫ w, (Y (Real.toNNReal s) w).toReal *
          (expNegMass q (Y (Real.toNNReal s) w)).toReal ∂P) := by sorry
