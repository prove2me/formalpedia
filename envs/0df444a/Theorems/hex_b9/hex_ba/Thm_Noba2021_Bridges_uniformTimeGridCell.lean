-- Prove2me | Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
-- name    : Noba2021.Bridges.uniformTimeGridCell
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:11.458608+00:00
-- url     : https://prove2.me/theorems/b9ba4d6f-70d1-5c31-8040-c88e717cb120
-- title:
--   Unique right-closed cell of a fixed-horizon uniform grid
-- statement:
--   An interior or terminal time belongs to exactly one right-closed uniform grid cell indexed by its ceiling.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.uniformTimeGridCell (T s : ℝ) (hT : 0 < T) (hs : s∈Ioc (0:ℝ) T) (n : ℕ) :
    let δ := T/((n:ℝ)+1)
    let k := ⌈s/δ⌉₊ - 1
    k < n+1 ∧ s∈Ioc ((k:ℝ)*δ) (((k:ℝ)+1)*δ) ∧
    ∀ j < n+1, s∈Ioc ((j:ℝ)*δ) (((j:ℝ)+1)*δ) → j=k := by sorry
