-- Prove2me | Theorems.hex_76.hex_e2.Thm_Mata2024_Bridges_interiorCashValueAnalytic
-- name    : Mata2024.Bridges.interiorCashValueAnalytic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:47:17.836742+00:00
-- url     : https://prove2.me/theorems/76e21be8-4c97-5f1f-922a-d2c9700c5f47
-- title:
--   InteriorCashValueAnalytic
-- statement:
--   The exact two-sided exit payoffs give the derivative of the dividend and injection cash value in the interior.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.interiorCashValueAnalytic {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q β b : ℝ) (hq : 0<q) (hβ : 0≤β) (hb : 0<b) :
    ContinuousOn (v M q β b) (Icc 0 b) ∧
      ∀ x∈Ioo 0 b,HasDerivAt (v M q β b) (phiUp M q b x+β*phiDown M q b x) x := by sorry
