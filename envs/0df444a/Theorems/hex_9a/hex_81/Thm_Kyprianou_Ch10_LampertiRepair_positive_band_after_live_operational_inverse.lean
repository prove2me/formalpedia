-- Prove2me | Theorems.hex_9a.hex_81.Thm_Kyprianou_Ch10_LampertiRepair_positive_band_after_live_operational_inverse
-- name    : Kyprianou.Ch10.LampertiRepair.positive_band_after_live_operational_inverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:49:00.773168+00:00
-- url     : https://prove2.me/theorems/9a816ba6-a8db-588e-b9d5-a9682d872590
-- title:
--   A live operational inverse admits a strict-surplus physical band
-- statement:
--   Right continuity keeps the mass finite and positive on a short interval beyond the true live inverse.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.positive_band_after_live_operational_inverse (Y : Time → Mass) (A : Time → Mass) (u : Time)
    (hRight : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hAbs : ∀ s t : Time, s ≤ t → (Y s = 0 ∨ Y s = ⊤) → Y t = Y s)
    (hBand : ∀ b : Time, (∀ r ≤ b, Y r ∈ Ioo (0 : Mass) ⊤) →
      ∃ d D : Time, 0 < d ∧ d ≤ D ∧ ∀ r ≤ b, (d : Mass) ≤ Y r ∧ Y r ≤ (D : Mass))
    (hInv : Clock.inverse A (u : Mass) ≠ ⊤)
    (hValue : Y (Clock.inverse A (u : Mass)).toNNReal ∈ Ioo (0 : Mass) ⊤) :
    ∃ b d D : Time, (u : Mass) < A b ∧ 0 < d ∧ d ≤ D ∧
      ∀ r ≤ b, (d : Mass) ≤ Y r ∧ Y r ≤ (D : Mass) := by
  sorry
