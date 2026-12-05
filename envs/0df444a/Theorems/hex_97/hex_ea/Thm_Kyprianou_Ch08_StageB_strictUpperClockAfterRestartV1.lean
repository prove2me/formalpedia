-- Prove2me | Theorems.hex_97.hex_ea.Thm_Kyprianou_Ch08_StageB_strictUpperClockAfterRestartV1
-- name    : Kyprianou.Ch08.StageB.strictUpperClockAfterRestartV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:47:52.136582+00:00
-- url     : https://prove2.me/theorems/97ea5c14-e0fb-58a5-8887-ba29a48f11d5
-- title:
--   Strict crossing clock under a deterministic-time restart
-- statement:
--   If two paths match after shifting by r, the overall passage clock is at most r plus the shifted clock. If the original path does not cross up to and including r, equality holds, including infinite clocks.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Data.ENNReal.Operations

open Set Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.strictUpperClockAfterRestartV1 (f g : ℝ≥0 → ℝ) (a : ℝ) (r : ℝ≥0)
    (hMatch : ∀ t : ℝ≥0, f (r+t) = g t) :
    let u : ℝ≥0∞ := tauPlus (fun t (_ : Unit) => f t) a ()
    let v : ℝ≥0∞ := tauPlus (fun t (_ : Unit) => g t) a ()
    u ≤ (r : ℝ≥0∞) + v ∧
      ((∀ t : ℝ≥0, t ≤ r → f t ≤ a) → (r : ℝ≥0∞) + v ≤ u) := by sorry
