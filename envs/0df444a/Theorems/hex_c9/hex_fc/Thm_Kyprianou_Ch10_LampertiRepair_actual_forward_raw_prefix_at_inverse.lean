-- Prove2me | Theorems.hex_c9.hex_fc.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_raw_prefix_at_inverse
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_raw_prefix_at_inverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:50:47.897358+00:00
-- url     : https://prove2.me/theorems/c9fc584a-84fe-5530-9fe1-14dc586bcac1
-- title:
--   Actual forward prefix before the live inverse is a stopped observation
-- statement:
--   Recover each coordinate of the population prefix from its actual reciprocal time in the stopped driver history.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_raw_prefix_at_inverse {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (F : Filtration Time m)
    (hStop : ∀ a : Time, IsStoppingTime F
      (fun w => Clock.inverse (Clock.reciprocal X.path w) (a : Mass)))
    (hCap : ∀ a r : Time, Measurable[F r] (fun w =>
      X.path (min (Clock.inverse (Clock.reciprocal X.path w) (a : Mass)) (r : Mass)).toNNReal w))
    (kill : Ω → Mass) (s : Time) :
    let θ (a : Time) (w : Ω) := Clock.inverse (Clock.reciprocal X.path w) (a : Mass)
    let H := fun w (b : {a : Time // a ≤ s}) =>
      ENNReal.ofReal (if θ b.1 w = ⊤ then 0 else X.path (θ b.1 w).toNNReal w)
    Measurable[(hStop s).measurableSpace] H ∧
      ∀ w, θ s w ≠ ⊤ → θ s w < kill w → θ s w < Levy.firstStrictNegative X.path w →
        ∀ b : {a : Time // a ≤ s}, H w b = lampertiForward X kill w b.1 := by
  sorry
