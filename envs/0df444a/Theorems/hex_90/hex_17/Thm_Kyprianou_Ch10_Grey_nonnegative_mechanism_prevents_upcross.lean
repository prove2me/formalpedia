-- Prove2me | Theorems.hex_90.hex_17.Thm_Kyprianou_Ch10_Grey_nonnegative_mechanism_prevents_upcross
-- name    : Kyprianou.Ch10.Grey.nonnegative_mechanism_prevents_upcross
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:52:38.042955+00:00
-- url     : https://prove2.me/theorems/9017fe45-aee0-54f3-aae6-82d8b7881ae9
-- title:
--   A nonnegative mechanism prevents upward cumulant crossings
-- statement:
--   Reverse the sign of the actual cumulant and apply the checked nonnegative-derivative downcrossing barrier on the time-shifted trajectory.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.nonnegative_mechanism_prevents_upcross (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) {s t a b : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hab : a < b)
    (hpos : ∀ v ∈ Icc a b, 0 ≤ Mechanism.psi T (Real.toNNReal v))
    (hstart : u s θ ≤ a) : u t θ < b := by sorry
