-- Prove2me | Theorems.hex_87.hex_78.Thm_Kyprianou_Ch08_StageB_source_gou_actual_H_martingale
-- name    : Kyprianou.Ch08.StageB.source_gou_actual_H_martingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:38:08.741397+00:00
-- url     : https://prove2.me/theorems/877893f6-8da9-5023-bc71-7ee505781991
-- title:
--   Discounted H martingale of the actual generalized OU process
-- statement:
--   For the actual generalized Ornstein–Uhlenbeck process, if the H-transform at the initial state is finite in its positive parameter domain, the exponentially discounted H-transform is a martingale in its given filtration.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_gou_actual_H_martingale {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [P.IsComplete] (M : GOUInput Ω P) (ψ : ℝ → ℝ) (y ν : ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P M.driver) ψ)
    (hLog : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure)
    (hIy : HIsIntegrable ψ M.meanReversion ν y) :
    Martingale (fun (t : ℝ≥0) w =>
      Real.exp (-(M.meanReversion*ν)*(t:ℝ))*Htransform ψ M.meanReversion ν (GOUPath M y t w))
      M.filtration P := by sorry
