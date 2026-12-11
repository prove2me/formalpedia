-- Prove2me | Theorems.hex_c7.hex_2b.Thm_Mata2024_Bridges_interiorExitDiscountContinuous
-- name    : Mata2024.Bridges.interiorExitDiscountContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:46:10.216286+00:00
-- url     : https://prove2.me/theorems/c72bde4e-b5e8-5234-9cb8-ea118e709dc4
-- title:
--   InteriorExitDiscountContinuous
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.interiorExitDiscountContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b) :
    ContinuousAt (phiUp M q b) x ∧ ContinuousAt (phiDown M q b) x := by sorry
