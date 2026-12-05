-- Prove2me | Theorems.hex_7a.hex_a3.Thm_Kyprianou_Ch08_StageB_deterministicLastExit_survivalKernelV1
-- name    : Kyprianou.Ch08.StageB.deterministicLastExit_survivalKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:16:29.966393+00:00
-- url     : https://prove2.me/theorems/7aa3d157-c698-5a97-86e3-0af033dd5de4
-- title:
--   Deterministic-time last exit distribution equals the integrated survival kernel
-- statement:
--   Deterministic-time last exit distribution equals the integrated survival kernel.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_66.hex_e6.Thm_Kyprianou_Ch08_StageB_lastExitShifted_le_iff_futureNonnegativeV1
import Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
import Theorems.hex_52.hex_12.Thm_Kyprianou_Ch08_StageB_deterministicReserveFuturePathProductV1
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.deterministicLastExit_survivalKernelV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (y : ℝ) :
    let g := fun x => P {w | NeverNegative A.X x w}
    Measurable g ∧ (∀ x < 0, g x = 0) ∧
    ∀ t : ℝ≥0, P {w | lastExitShifted A.X y w ≤ (t : WithTop ℝ≥0)} =
      ∫⁻ w, g (y + A.X t w) ∂P := by sorry
