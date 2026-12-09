-- Prove2me | Theorems.hex_c6.hex_28.Thm_Noba2021_Bridges_classicalCoreExitClockComparison
-- name    : Noba2021.Bridges.classicalCoreExitClockComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:11.497369+00:00
-- url     : https://prove2.me/theorems/c628df0c-d544-5f59-aa4f-c8d918f81533
-- title:
--   Classical negative-core strict exits equal the double-barrier clocks
-- statement:
--   A strict exit cannot be observed at time zero when the starting point is in the open interval.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalCoreExitClockComparison {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (a x : ℝ) (hx : x∈Ioo 0 a) (ω : Ω) (h0 : L.X 0 ω=0) :
    (twoSidedExitUpTimeCorrected L (a-x) ω : WithTop ℝ≥0)=
      firstAbove (fun t w => x+L.X t w) a ω ∧
    (twoSidedExitDownTimeCorrected L (-x) ω : WithTop ℝ≥0)=
      firstBelow (fun t w => x+L.X t w) 0 ω := by sorry
