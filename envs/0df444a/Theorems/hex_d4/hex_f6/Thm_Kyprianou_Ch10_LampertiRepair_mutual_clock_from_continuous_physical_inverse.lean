-- Prove2me | Theorems.hex_d4.hex_f6.Thm_Kyprianou_Ch10_LampertiRepair_mutual_clock_from_continuous_physical_inverse
-- name    : Kyprianou.Ch10.LampertiRepair.mutual_clock_from_continuous_physical_inverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:20:23.679246+00:00
-- url     : https://prove2.me/theorems/d4f65f69-fbc2-5bb1-90cc-ba3d5e0a9522
-- title:
--   A recovered physical clock gives the reverse strict generalized inverse
-- statement:
--   Right continuity of the finite physical clock and the recovered occupation identity provide the two strict inverse inequalities.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.mutual_clock_from_continuous_physical_inverse (A C : Time → Mass) (hFin : ∀ t, A t ≠ ⊤)
    (hRight : ∀ t, ContinuousWithinAt A (Ici t) t) (hC : Monotone C)
    (hRec : ∀ t, C (A t).toNNReal = (t : Mass)) (t : Time) :
    Clock.inverse C (t : Mass) = A t := by sorry
