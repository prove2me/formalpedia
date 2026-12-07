-- Prove2me | Theorems.hex_da.hex_02.Thm_Kyprianou_Ch10_LampertiRepair_zero_splice_contradicts_monotone_path_support
-- name    : Kyprianou.Ch10.LampertiRepair.zero_splice_contradicts_monotone_path_support
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:21:14.190264+00:00
-- url     : https://prove2.me/theorems/da020dbb-78f7-5a86-a7df-5ecf17104de1
-- title:
--   A positive-start monotone driver law excludes an endogenous zero splice
-- statement:
--   If a zero splice occurred, right continuity of the fresh zero-start copy and positive lifetime would yield a live rational observation below the original positive mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.zero_splice_contradicts_monotone_path_support (V : Time → ℝ × ℝ) (L ζ : Mass) (X : Time → ℝ) (x : ℝ)
    (hx : 0 < x) (hζ : 0 < ζ) (h0 : X 0 = 0)
    (hRC : ContinuousWithinAt X (Ici (0:Time)) 0)
    (hSplice : ∀ t : Time, L < (t : Mass) →
      V t = if ((t - L.toNNReal : Time) : Mass) < ζ then (X (t - L.toNNReal),0) else (0,1))
    (hLaw : ∀ q : ℚ, let y := V (Real.toNNReal (q : ℝ)); y.2 = 0 → x ≤ y.1) :
    L = ⊤ := by
  sorry
