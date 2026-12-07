-- Prove2me | Theorems.hex_7e.hex_8b.Thm_Kyprianou_Ch10_LampertiRepair_finite_left_clock_preserves_path_left_limit
-- name    : Kyprianou.Ch10.LampertiRepair.finite_left_clock_preserves_path_left_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:21:51.114034+00:00
-- url     : https://prove2.me/theorems/7e8b66aa-8028-52dc-a108-d07bb40d8b1c
-- title:
--   Finite left clock limits preserve one-sided path limits
-- statement:
--   The clock is eventually constant or approaches its finite bound from below.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Monotone

open Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_left_clock_preserves_path_left_limit (θ : Time → Mass) (hm : Monotone θ) (t : Time) (ht : 0 < t)
    (b : Mass) (hb : b ≠ ⊤) (hSup : b = sSup (θ '' Iio t))
    (X XL : Time → ℝ)
    (hX : ∀ a : Time, 0 < a → Tendsto X (𝓝[Iio a] a) (𝓝 (XL a))) :
    ∃ l : ℝ, Tendsto (fun s : Time => X (θ s).toNNReal) (𝓝[Iio t] t) (𝓝 l) := by
  sorry
