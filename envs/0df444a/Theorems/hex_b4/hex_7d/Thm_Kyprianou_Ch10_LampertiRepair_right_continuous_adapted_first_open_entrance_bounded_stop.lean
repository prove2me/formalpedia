-- Prove2me | Theorems.hex_b4.hex_7d.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_adapted_first_open_entrance_bounded_stop
-- name    : Kyprianou.Ch10.LampertiRepair.right_continuous_adapted_first_open_entrance_bounded_stop
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:55:37.07322+00:00
-- url     : https://prove2.me/theorems/b47d5821-cb6e-533c-81ff-a3e0c841f75d
-- title:
--   The actual first entry of a right-continuous path into an open set is a bounded stopping time after truncation
-- statement:
--   Record whether a rational observation has entered the open set. The adapted monotone record gives a stopping inverse, and right continuity identifies its exact value with the original first entry after truncation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.right_continuous_adapted_first_open_entrance_bounded_stop
    {Ω S : Type*} [m : MeasurableSpace Ω] [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (F : Filtration Time m) (X : Time → Ω → S)
    (hX : ∀ t, Measurable[F t] (X t))
    (U : Set S) (hU : IsOpen U) (T : Time) :
    ∃ b : Ω → Mass, IsStoppingTime F.rightCont b ∧ (∀ w, b w ≤ (T : Mass)) ∧
      ∀ w, (∀ a, ContinuousWithinAt (fun t => X t w) (Ici a) a) →
        b w = min (sInf {v : Mass | v ≠ ⊤ ∧ X v.toNNReal w ∈ U}) (T : Mass) := by sorry
