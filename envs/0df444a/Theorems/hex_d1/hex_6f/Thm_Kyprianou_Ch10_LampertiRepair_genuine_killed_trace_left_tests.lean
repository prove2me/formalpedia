-- Prove2me | Theorems.hex_d1.hex_6f.Thm_Kyprianou_Ch10_LampertiRepair_genuine_killed_trace_left_tests
-- name    : Kyprianou.Ch10.LampertiRepair.genuine_killed_trace_left_tests
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:51:13.421138+00:00
-- url     : https://prove2.me/theorems/d16fbc90-e7bf-5fb1-b91a-30d28bade729
-- title:
--   A genuine killed driver satisfies both left-seam tests
-- statement:
--   The endogenous strict downcrossing has left height zero, and external killing reveals the actual left limit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.genuine_killed_trace_left_tests {D : Type} [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths D) (w : D) (C : Mass)
    (hR : ∀ t : Time, ContinuousWithinAt (fun s => X.path s w) (Ici t) t)
    (L : (Time → ℝ × ℝ) → Mass) (seam : (Time → ℝ × ℝ) → ℝ)
    (hSeam : ∀ (f : Time → ℝ) (s : Time) (v : ℝ), 0 < s →
      Tendsto f (𝓝[<] s) (𝓝 v) →
      let p (t : Time) : ℝ × ℝ := if t < s then (f t,0) else (0,1)
      L p = (s : Mass) → seam p = v) :
    let V (t : Time) : ℝ × ℝ := if (t : Mass) < C then (X.path t w,0) else (0,1)
    let B := min (Levy.firstStrictNegative X.path w) C
    (∀ t : Time, (t : Mass) < C → ContinuousWithinAt (fun s => (V s).1) (Ici t) t) ∧
    ((0 : Mass) < B → B < C → Tendsto (fun s => (V s).1) (𝓝[<] B.toNNReal) (𝓝 0)) ∧
    (L V = C → 0 < C → C ≠ ⊤ → Tendsto (fun s => (V s).1) (𝓝[<] C.toNNReal) (𝓝 (seam V))) := by
  sorry
