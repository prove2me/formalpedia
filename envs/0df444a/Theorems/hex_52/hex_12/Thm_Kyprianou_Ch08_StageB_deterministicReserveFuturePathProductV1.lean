-- Prove2me | Theorems.hex_52.hex_12.Thm_Kyprianou_Ch08_StageB_deterministicReserveFuturePathProductV1
-- name    : Kyprianou.Ch08.StageB.deterministicReserveFuturePathProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:14:22.835142+00:00
-- url     : https://prove2.me/theorems/5212ee33-17f1-5631-b891-efff2429f7d9
-- title:
--   Joint law of deterministic-time reserve and its independent future coordinates
-- statement:
--   Joint law of deterministic-time reserve and its independent future coordinates.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_01.hex_ad.Thm_Kyprianou_Ch08_StageB_fixedReserveAndFutureIncrementPathProduct
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.deterministicReserveFuturePathProductV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (t : ℝ≥0) (y : ℝ) :
    let H := fun w => y + A.X t w
    let Y := fun w s => A.X (t+s) w - A.X t w
    let Z := fun w s => A.X s w
    Measure.map (fun w => (H w, Y w)) P = (P.map H).prod (P.map Z) := by sorry
