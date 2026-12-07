-- Prove2me | Theorems.hex_da.hex_92.Thm_Kyprianou_Ch10_LampertiRepair_first_strict_lower_band_passage_has_exact_contact
-- name    : Kyprianou.Ch10.LampertiRepair.first_strict_lower_band_passage_has_exact_contact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:25:51.665627+00:00
-- url     : https://prove2.me/theorems/da923c47-dc37-5f91-be90-dfd02289a5be
-- title:
--   A finite first strict lower passage of a path with no downward jumps hits the boundary exactly
-- statement:
--   The right limit bounds the value above by the lower barrier, while the actual left limit and the absence of a downward jump give the reverse inequality. The starting-boundary case is included.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.first_strict_lower_band_passage_has_exact_contact (f : Time → Mass) (a : Mass)
    (hInit : a ≤ f 0)
    (hR : ∀ t, Tendsto f (𝓝[≥] t) (𝓝 (f t)))
    (hL : ∀ t > 0, ∃ l : Mass, Tendsto f (𝓝[<] t) (𝓝 l))
    (hN : ∀ t > 0, ∀ l : Mass, Tendsto f (𝓝[<] t) (𝓝 l) → l ≤ f t)
    (t : Time)
    (hHit : sInf {v : Mass | v ≠ ⊤ ∧ f v.toNNReal < a} = (t : Mass)) :
    f t = a := by sorry
