-- Prove2me | Theorems.hex_af.hex_62.Thm_Kyprianou_Ch05_exercise52SubordinatorGapEventAEV1
-- name    : Kyprianou.Ch05.exercise52SubordinatorGapEventAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T18:20:22.281937+00:00
-- url     : https://prove2.me/theorems/af62b040-a83c-5887-91f8-5760b2042826
-- title:
--   The positive-axis passage tail of an unkilled subordinator equals its rational gap event almost surely
-- statement:
--   The positive-axis passage tail of an unkilled subordinator equals its rational gap event almost surely
-- source:
--   Kyprianou (2006), Exercise 5.2(ii), renewal comparison

import Mathlib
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

theorem Kyprianou.Ch05.exercise52SubordinatorGapEventAEV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → ℝ) (deathX : Omega → WithTop NNReal)
    (hX : IsKilledSubordinator P X deathX 0)
    (hLeft : IsLeftLimitVersion P X Xleft)
    (x u y : ℝ) (hx : 0 < x) (hu : 0 < u) (hy : 0 < y) :
    ∀ᵐ w ∂P,
      (PassageFinite X deathX x w ∧ passageOvershoot X deathX x w ∈ Ioi u ∧
        passageUndershoot X Xleft deathX x w ∈ Ioi y) ↔
      (fun t => X t w) ∈ {g : NNReal → ℝ | ∃ a b : ℚ, (a : ℝ) < x - y ∧ x + u < (b : ℝ) ∧
      (∀ q : ℚ, g (Real.toNNReal q) ≤ (a : ℝ) ∨ (b : ℝ) ≤ g (Real.toNNReal q)) ∧
      ∃ q : ℚ, (b : ℝ) ≤ g (Real.toNNReal q)} := by
  sorry
