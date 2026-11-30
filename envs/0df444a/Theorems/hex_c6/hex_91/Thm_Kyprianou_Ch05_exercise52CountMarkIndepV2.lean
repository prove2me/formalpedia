-- Prove2me | Theorems.hex_c6.hex_91.Thm_Kyprianou_Ch05_exercise52CountMarkIndepV2
-- name    : Kyprianou.Ch05.exercise52CountMarkIndepV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T18:44:51.128804+00:00
-- url     : https://prove2.me/theorems/c6918603-e67d-4852-ab62-0defc5252ad3
-- title:
--   The arrival count is measurable and independent of the entire mark sequence
-- statement:
--   The arrival count is measurable and independent of the entire mark sequence
-- source:
--   Kyprianou (2006), Exercise 5.2(ii)

import Mathlib
import Definitions.hex_74.hex_7d.Def_levy_foundations_jumpCount
import Definitions.hex_6e.hex_44.Def_levy_foundations_arrival
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set
open Kyprianou.Ch05

theorem Kyprianou.Ch05.exercise52CountMarkIndepV2
    {Lambda : Type} [MeasurableSpace Lambda] (Q : Measure Lambda)
    [IsProbabilityMeasure Q] (arrival marks : ℕ → Lambda → ℝ)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hd : LevyFoundations.IsCompoundPoissonDriver arrival marks 1 F Q) (t : NNReal) :
    let N := fun w => LevyFoundations.jumpCount
      (fun n => LevyFoundations.arrival arrival n w) (t : ℝ)
    Measurable N ∧ IndepFun N (fun w n => marks n w) Q := by
  sorry
