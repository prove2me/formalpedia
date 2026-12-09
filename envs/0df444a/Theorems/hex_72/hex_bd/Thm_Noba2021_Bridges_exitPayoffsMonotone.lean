-- Prove2me | Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone
-- name    : Noba2021.Bridges.exitPayoffsMonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:10:52.709051+00:00
-- url     : https://prove2.me/theorems/72bd3a1b-eaa8-582b-bd88-733c01bf375a
-- title:
--   Monotonicity of the competing barrier exit transforms
-- statement:
--   Coupled path exits from ordered starting reserves give opposite monotonicity of the two discounted exit probabilities.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_a8.hex_e1.Thm_Noba2021_Bridges_competingExitPayoffMeasurable
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.exitPayoffsMonotone {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 ≤ q) :
    Monotone (phiUp M q a) ∧ Antitone (phiDown M q a) := by sorry
