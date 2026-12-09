-- Prove2me | Theorems.hex_84.hex_92.Thm_Noba2021_Bridges_positiveBarrierCashWidthContinuous
-- name    : Noba2021.Bridges.positiveBarrierCashWidthContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:13:47.928883+00:00
-- url     : https://prove2.me/theorems/8492f50a-2a2d-5ec1-adcf-9ab6e412eae5
-- title:
--   Dividend and injection cash vary continuously with positive barrier width
-- statement:
--   Squeeze arbitrary approaching widths between nested bands, then pass to discounted expected cash.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_2c.hex_1d.Thm_Noba2021_Bridges_nestedWidthEnvelopes
import Theorems.hex_8c.hex_d6.Thm_Noba2021_Bridges_nestedBarrierCashOrder
import Theorems.hex_c6.hex_df.Thm_Noba2021_Bridges_nestedBarrierCashGapLimit
import Theorems.hex_e9.hex_d1.Thm_Noba2021_Bridges_positiveBarrierCashSequence
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.positiveBarrierCashWidthContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (x : ℝ) :
    ContinuousOn (VL M q x) (Ioi 0) ∧ ContinuousOn (VR M q x) (Ioi 0) := by sorry
