-- Prove2me | Theorems.hex_b2.hex_fe.Thm_Kyprianou_Ch08_StageB_strictUpperExitFiniteContactV1
-- name    : Kyprianou.Ch08.StageB.strictUpperExitFiniteContactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:40:36.737369+00:00
-- url     : https://prove2.me/theorems/b2fe1693-1843-5c28-ba61-ae3d5dcf7ff9
-- title:
--   Exact finite upper barrier contact
-- statement:
--   The stated pathwise barrier or analytic limit property.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.strictUpperExitFiniteContactV1 (f : ℝ≥0 → ℝ) (a : ℝ) (h0 : f 0 ≤ a)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hj : ∀ t > 0, ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l) ∧ f t ≤ l) :
    let τ := tauPlus (fun t (_ : Unit) => f t) a ()
    (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ → f t ≤ a) ∧
    (∀ t : ℝ≥0, τ = (t : WithTop ℝ≥0) → f t = a) := by sorry
