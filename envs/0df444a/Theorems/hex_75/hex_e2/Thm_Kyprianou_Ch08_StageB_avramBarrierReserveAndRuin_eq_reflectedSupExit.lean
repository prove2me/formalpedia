-- Prove2me | Theorems.hex_75.hex_e2.Thm_Kyprianou_Ch08_StageB_avramBarrierReserveAndRuin_eq_reflectedSupExit
-- name    : Kyprianou.Ch08.StageB.avramBarrierReserveAndRuin_eq_reflectedSupExit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T10:49:03.417281+00:00
-- url     : https://prove2.me/theorems/75e204dc-d4f1-56e5-9265-039dcbcfbe42
-- title:
--   Avram barrier surplus and Chapter 8 drawdown share the same exit clock
-- statement:
--   Start the Avram dividend barrier reserve at a minus x, with zero at most x at most a. The controlled reserve at every time equals a minus the Chapter 8 drawdown started at x. The strict ruin time therefore equals the drawdown exit time.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes with Applications (2006), Chapter 8, Theorem 8.10(i) (supporting lemma).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set
open scoped NNReal ENNReal

open Kyprianou.Ch08

/-- The Avram controlled surplus from reserve a-x is a minus the Chapter 8 drawdown
    started at x. Consequently their strict exit clocks coincide, including time zero. -/

theorem Kyprianou.Ch08.StageB.avramBarrierReserveAndRuin_eq_reflectedSupExit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (x a : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ω : Ω) :
    (∀ t : ℝ≥0,
      AvramDividend.Classical.riskProcess A (a - x)
          (AvramDividend.Classical.barrierStrategy A (a - x) a) t ω =
        a - reflectAtSup A.X x t ω) ∧
    AvramDividend.Classical.ruinTime A (a - x)
        (AvramDividend.Classical.barrierStrategy A (a - x) a) ω =
      (reflectedSupExit A.X x a ω : ℝ≥0∞) := by sorry
