-- Prove2me | Theorems.hex_9d.hex_22.Thm_positiveMeanHalflineKilledOccupationAboveStartV1
-- name    : positiveMeanHalflineKilledOccupationAboveStartV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:51:20.344991+00:00
-- url     : https://prove2.me/theorems/9d2221aa-7f25-5520-ac23-8b7bd10c0cb7
-- title:
--   Undiscounted occupation above the initial level of a positive-mean risk process
-- statement:
--   For a spectrally negative process with positive finite mean, its occupation above its starting level before ruin has constant density: its probability of never being ruined divided by the mean.
-- source:
--   Kyprianou (2006), Chapters 7 and 8: positive rectangle ruin law

import Mathlib
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_4a.hex_ad.Thm_Kyprianou_Ch08_StageB_p2m88_halfline_occupation_set_identity
import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem positiveMeanHalflineKilledOccupationAboveStartV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (m : ℝ)
    (hI : Integrable (D.X 1) P) (hM : (∫ w, D.X 1 w ∂P) = m) (hm : 0 < m)
    (x : ℝ) (hx : 0 ≤ x) (A : Set ℝ) (hA : MeasurableSet A) (hAx : A ⊆ Ioi x) :
    (∫⁻ t : NNReal, P {w | (t : WithTop NNReal) < tauMinus (shifted D.X x) 0 w ∧
        shifted D.X x t w ∈ A} ∂positiveTimeLebesgue) =
      ENNReal.ofReal ((1 - downExpectation P D.X 0 x) / m) * volume A := by sorry
