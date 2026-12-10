-- Prove2me | Theorems.hex_93.hex_7a.Thm_Mata2024_Bridges_barrierCashWidthSqueezeFromUnitMoment
-- name    : Mata2024.Bridges.barrierCashWidthSqueezeFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:32.808562+00:00
-- url     : https://prove2.me/theorems/937ad950-f13b-5b45-b286-849b8c8e24d1
-- title:
--   barrierCashWidthSqueezeFromUnitMoment
-- statement:
--   Paired excursion counts squeeze the width derivative of dividend and injection cash for any integrable unit increment.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.barrierCashWidthSqueezeFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (q x a b : ℝ) (hq : 0<q) (ha : 0<a) (hab : a<b) :
    let den (u : ℝ) := 1-nu M q u*nuX M q 0 u
    let l (u : ℝ) := nuX M q x u/den u
    let r (u : ℝ) := nuX M q x u*nu M q u/den u
    l b ≤ (VL M q x a-VL M q x b)/(b-a) ∧ (VL M q x a-VL M q x b)/(b-a) ≤ l a ∧
    r b ≤ (VR M q x a-VR M q x b)/(b-a) ∧ (VR M q x a-VR M q x b)/(b-a) ≤ r a := by sorry
