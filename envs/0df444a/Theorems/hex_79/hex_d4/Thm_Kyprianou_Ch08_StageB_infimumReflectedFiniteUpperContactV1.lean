-- Prove2me | Theorems.hex_79.hex_d4.Thm_Kyprianou_Ch08_StageB_infimumReflectedFiniteUpperContactV1
-- name    : Kyprianou.Ch08.StageB.infimumReflectedFiniteUpperContactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:31:41.847258+00:00
-- url     : https://prove2.me/theorems/79d434e0-caa0-5cb6-a192-f98546979ff1
-- title:
--   Finite upper passage of an infimum-reflected path contacts the barrier
-- statement:
--   Infimum reflection preserves right-continuity and a locally bounded càdlàg path with no upward jumps, started strictly below a positive barrier, reaches that barrier exactly at its finite strict crossing time.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_b2.hex_8b.Thm_AvramDividend_Classical_intervalSup_right_continuous_of_right_continuous
import Theorems.hex_4a.hex_da.Thm_Kyprianou_Ch08_StageB_strictUpperClockWeakContactOfRightContinuityV1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Pointwise
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.infimumReflectedFiniteUpperContactV1 (f : ℝ≥0 → ℝ) (h0 : f 0 = 0)
    (hRc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s})
    (hLl : ∀ t : ℝ≥0, 0 < t → ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l))
    (hNoUp : ∀ (t : ℝ≥0) (l : ℝ), 0 < t → Tendsto f (𝓝[<] t) (𝓝 l) → f t ≤ l)
    (x a : ℝ) (hx : 0 ≤ x) (hxa : x < a) :
    let X := fun t (_ : Unit) => f t
    (∀ t, ContinuousWithinAt (fun s => reflectAtInf X x s ()) (Ici t) t) ∧
    ∀ r : ℝ≥0, reflectedInfExit X x a () = (r : WithTop ℝ≥0) →
      reflectAtInf X x r () = a := by sorry
