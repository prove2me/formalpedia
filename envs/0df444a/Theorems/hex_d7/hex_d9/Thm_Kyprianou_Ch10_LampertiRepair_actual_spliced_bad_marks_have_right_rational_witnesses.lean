-- Prove2me | Theorems.hex_d7.hex_d9.Thm_Kyprianou_Ch10_LampertiRepair_actual_spliced_bad_marks_have_right_rational_witnesses
-- name    : Kyprianou.Ch10.LampertiRepair.actual_spliced_bad_marks_have_right_rational_witnesses
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:19:39.14115+00:00
-- url     : https://prove2.me/theorems/d7d988d6-e9db-5a93-9dbd-b48ec1a34ab2
-- title:
--   Strict bad marks of the actual splice are seen by the rational observer
-- statement:
--   The cemetery remains present and a strictly negative fresh coordinate persists to the right by right continuity. No spurious bad mark is recorded at the zero splice.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_spliced_bad_marks_have_right_rational_witnesses (V : Time → ℝ × ℝ) (L ζ : Mass) (Z : Bool)
    (X : Time → ℝ) (hX : ∀ t, ContinuousWithinAt X (Ici t) t)
    (hBefore : ∀ t : Time, (t : Mass) < L → (V t).2 = 0 ∧ 0 ≤ (V t).1)
    (hCem : Z = false → ∀ t : Time, L ≤ (t : Mass) → V t = (0,1))
    (hZero : Z = true → L ≠ ⊤ → V L.toNNReal = (0,0))
    (hSplice : Z = true → ∀ t : Time, L < (t : Mass) →
      V t = if ((t - L.toNNReal : Time) : Mass) < ζ then (X (t - L.toNNReal),0) else (0,1)) :
    ∀ (t : Time) (a : Mass), ((V t).2 ≠ 0 ∨ (V t).1 < 0) → (t : Mass) < a →
      ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧
        ((V (Real.toNNReal (q : ℝ))).2 ≠ 0 ∨ (V (Real.toNNReal (q : ℝ))).1 < 0) := by sorry
