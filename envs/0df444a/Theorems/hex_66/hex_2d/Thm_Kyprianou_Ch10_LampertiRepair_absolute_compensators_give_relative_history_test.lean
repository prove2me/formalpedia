-- Prove2me | Theorems.hex_66.hex_2d.Thm_Kyprianou_Ch10_LampertiRepair_absolute_compensators_give_relative_history_test
-- name    : Kyprianou.Ch10.LampertiRepair.absolute_compensators_give_relative_history_test
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:59:18.172542+00:00
-- url     : https://prove2.me/theorems/662dafa8-b020-5830-baf6-11e275e3ef49
-- title:
--   The compensated equality on earlier events gives the corresponding relative test
-- statement:
--   Use signed time-integral additivity on almost every section, then integrate the difference on the earlier event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.absolute_compensators_give_relative_history_test {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (H : ℝ × Ω → ℝ) (ψ a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (A : Set Ω)
    (hEach : ∀ t : ℝ, Integrable (fun w => H (t,w)) (P.restrict A))
    (hJoint : ∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod (P.restrict A)))
    (hTest :
      (∫ w in A, H (b,w) - ψ * (∫ t in (0:ℝ)..b,H (t,w)) ∂P) =
        ∫ w in A, H (a,w) - ψ * (∫ t in (0:ℝ)..a,H (t,w)) ∂P) :
    (∫ w in A, H (b,w) - ψ * (∫ t in a..b,H (t,w)) ∂P) =
      ∫ w in A, H (a,w) ∂P := by sorry
