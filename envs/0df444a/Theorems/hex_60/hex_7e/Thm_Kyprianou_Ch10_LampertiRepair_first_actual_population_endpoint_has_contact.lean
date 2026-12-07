-- Prove2me | Theorems.hex_60.hex_7e.Thm_Kyprianou_Ch10_LampertiRepair_first_actual_population_endpoint_has_contact
-- name    : Kyprianou.Ch10.LampertiRepair.first_actual_population_endpoint_has_contact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:10:39.598285+00:00
-- url     : https://prove2.me/theorems/607ec217-297f-55ad-a840-d74af17ed9cf
-- title:
--   The first finite population endpoint is attained on the actual right-continuous path
-- statement:
--   Every earlier observation is positive and finite. If the boundary observation were also positive finite, right continuity would give a short interval with no endpoint, contrary to its first-entry infimum.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.first_actual_population_endpoint_has_contact (f : Time → Mass)
    (hR : ∀ t, Tendsto f (𝓝[≥] t) (𝓝 (f t))) :
    let e := sInf {t : Mass | t ≠ ⊤ ∧ (f t.toNNReal = 0 ∨ f t.toNNReal = ⊤)}
    (∀ t : Time, (t : Mass) < e → 0 < f t ∧ f t < ⊤) ∧
      (∀ b : Time, e = (b : Mass) → f b = 0 ∨ f b = ⊤) := by sorry
