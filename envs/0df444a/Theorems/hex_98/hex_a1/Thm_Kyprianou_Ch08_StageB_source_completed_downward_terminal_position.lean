-- Prove2me | Theorems.hex_98.hex_a1.Thm_Kyprianou_Ch08_StageB_source_completed_downward_terminal_position
-- name    : Kyprianou.Ch08.StageB.source_completed_downward_terminal_position
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:42:08.090841+00:00
-- url     : https://prove2.me/theorems/98a1ca59-215c-5b04-b818-e99397f22491
-- title:
--   Measurability of the completed downward clock and terminal position
-- statement:
--   For the Chapter 8 source process, the first strict downcrossing clock and the reflected terminal position are measurable on the completion of the source probability space, with time zero used for an infinite clock.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Exercise 8.12 (supporting result).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_completed_downward_terminal_position (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (a : ℝ) :
    let N := fun (t : ℝ≥0) (w : Ω) => -D.X t w
    let T := firstEntranceTime N 0 (Ioi a)
    (@Measurable (NullMeasurableSpace Ω P) _ _ _ T) ∧
    (@Measurable (NullMeasurableSpace Ω P) ℝ _ _
      (fun w => -D.X ((T w).untopD 0) w)) := by sorry
