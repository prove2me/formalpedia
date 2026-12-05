-- Prove2me | Theorems.hex_74.hex_20.Thm_Kyprianou_Ch08_StageB_firstZeroReturnClockAsRuinPlusFreshUpcrossing
-- name    : Kyprianou.Ch08.StageB.firstZeroReturnClockAsRuinPlusFreshUpcrossing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:19:34.603851+00:00
-- url     : https://prove2.me/theorems/7420a650-69a6-5ad5-898f-43fb3a855dc2
-- title:
--   Actual zero return clock is ruin time plus fresh-path strict upcrossing
-- statement:
--   For a path with a strictly negative ruin value, no upward jumps, no earlier positive-time zero and positive right departure at any zero, the actual first zero time equals the ruin time plus the time taken by actual future increments to cross the ruin deficit.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_07.hex_38.Thm_Kyprianou_Ch08_StageB_firstZeroReturnAsStrictPostRuinUpcrossing
import Mathlib.Data.ENNReal.Operations

open Filter MeasureTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- After a strict ruin jump, the actual first zero clock is the
    initial ruin time plus the strict upward passage clock of the
    actual future increments through the ruin deficit. -/

theorem Kyprianou.Ch08.StageB.firstZeroReturnClockAsRuinPlusFreshUpcrossing (f ell : ℝ≥0 → ℝ) (r : ℝ≥0) (hr : f r < 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (hDeparture : ∀ t, f t = 0 → ∃ e : ℝ≥0, 0 < e ∧
      ∀ u : ℝ≥0, 0 < u → u < e → 0 < f (t + u))
    (hPrior : ∀ t : ℝ≥0, 0 < t → f t = 0 → r ≤ t) :
    hitNegative (fun t (_ : Unit) => f t) 0 () =
      (r : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => f (r+t) - f r) (-f r) () := by sorry
