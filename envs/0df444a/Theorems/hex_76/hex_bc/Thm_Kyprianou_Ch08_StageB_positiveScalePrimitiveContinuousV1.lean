-- Prove2me | Theorems.hex_76.hex_bc.Thm_Kyprianou_Ch08_StageB_positiveScalePrimitiveContinuousV1
-- name    : Kyprianou.Ch08.StageB.positiveScalePrimitiveContinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:15:52.852992+00:00
-- url     : https://prove2.me/theorems/76bc0c33-5c60-5a72-af6c-f7286082ea82
-- title:
--   Continuity and positivity of a damped scale-plus-primitive function
-- statement:
--   A continuous nonnegative function on the nonnegative half-line remains continuous and nonnegative after adding a nonnegative multiple of its primitive starting at zero and multiplying by a nonnegative scalar.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Lattice

open MeasureTheory Set

set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.positiveScalePrimitiveContinuousV1 (F : ℝ → ℝ)
    (hF : ContinuousOn F (Ici 0)) (hF0 : ∀ x, 0 ≤ x → 0 ≤ F x)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : 0 ≤ θ) :
    let U := fun x : ℝ => d * (F x + θ * ∫ y in (0 : ℝ)..x, F y)
    ContinuousOn U (Ici 0) ∧ (∀ x, 0 ≤ x → 0 ≤ U x) := by sorry
