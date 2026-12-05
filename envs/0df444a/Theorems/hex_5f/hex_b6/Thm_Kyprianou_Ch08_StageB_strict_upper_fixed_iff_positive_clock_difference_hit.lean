-- Prove2me | Theorems.hex_5f.hex_b6.Thm_Kyprianou_Ch08_StageB_strict_upper_fixed_iff_positive_clock_difference_hit
-- name    : Kyprianou.Ch08.StageB.strict_upper_fixed_iff_positive_clock_difference_hit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:33.300312+00:00
-- url     : https://prove2.me/theorems/5fb6ce57-688d-51ed-85ca-20026ff22cce
-- title:
--   Positive clock fixed point is a zero visit of time minus clock
-- statement:
--   For the strict upper passage clock with its zero fallback, existence of a positive fixed point is equivalent to a positive visit to zero by chronological time minus that clock. The fallback cannot create a positive fixed point.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_61.hex_69.Def_Kyprianou_Ch01_ExplicitLevyExamples

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal
open Kyprianou.Ch01 Kyprianou.Ch08

/-- The finite-valued Brownian clock's fallback value zero cannot
create a positive fixed point. Its fixed points are exactly
the positive zero visits of the clock difference. -/

theorem Kyprianou.Ch08.StageB.strict_upper_fixed_iff_positive_clock_difference_hit {Ω : Type} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (w : Ω) :
    let T : ℝ≥0 → Ω → ℝ := fun s z =>
      if s = 0 then 0 else match firstUpperPassage B (s : ℝ) z with
        | none => 0
        | some r => (r : ℝ)
    (∃ t : ℝ≥0, 0 < t ∧ firstUpperPassage B (t : ℝ) w = (t : WithTop ℝ≥0)) ↔
      hitNegative (fun t z => (t : ℝ) - T t z) 0 w ≠ ⊤ := by sorry
