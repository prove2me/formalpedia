-- Prove2me | Theorems.hex_4a.hex_da.Thm_Kyprianou_Ch08_StageB_strictUpperClockWeakContactOfRightContinuityV1
-- name    : Kyprianou.Ch08.StageB.strictUpperClockWeakContactOfRightContinuityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:46:05.322483+00:00
-- url     : https://prove2.me/theorems/4adad7d4-3520-5877-b96a-03bcdaa2e7f5
-- title:
--   Weak contact at a finite strict passage clock
-- statement:
--   For an everywhere right-continuous real path, a strict crossing bounds its first clock from above; before the clock there is no strict crossing; and at a finite clock the path value is at least the threshold.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.strictUpperClockWeakContactOfRightContinuityV1 (f : ℝ≥0 → ℝ)
    (hf : ∀ r, ContinuousWithinAt f (Ici r) r) (a : ℝ) :
    let u := tauPlus (fun t (_ : Unit) => f t) a ()
    (∀ t : ℝ≥0, 0 < t → a < f t → u ≤ (t : WithTop ℝ≥0)) ∧
    (∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) < u → f t ≤ a) ∧
    ∀ r : ℝ≥0, u = (r : WithTop ℝ≥0) → a ≤ f r := by sorry
