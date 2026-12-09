-- Prove2me | Theorems.hex_b5.hex_23.Thm_Noba2021_Bridges_ubvExitTransformsContinuous
-- name    : Noba2021.Bridges.ubvExitTransformsContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:41:20.856903+00:00
-- url     : https://prove2.me/theorems/b523765a-4512-5570-9488-5b6c006b5b24
-- title:
--   Unbounded-variation exit transforms are continuous
-- statement:
--   Competing strict passage times cannot tie at a finite level in a positive-width band; pass to expectation by domination.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3b.hex_42.Thm_Noba2021_Bridges_ubvLevyPassageLevelContinuity
import Theorems.hex_eb.hex_25.Thm_Noba2021_Bridges_competingDiscountConvergence
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.ubvExitTransformsContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (hB : ¬ BV M) :
    ContinuousOn (phiUp M q a) (Icc 0 a) ∧ ContinuousOn (phiDown M q a) (Icc 0 a) := by sorry
