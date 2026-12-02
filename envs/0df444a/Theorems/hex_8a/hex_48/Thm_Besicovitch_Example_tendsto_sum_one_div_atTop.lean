-- Prove2me | Theorems.hex_8a.hex_48.Thm_Besicovitch_Example_tendsto_sum_one_div_atTop
-- name    : Besicovitch.Example.tendsto_sum_one_div_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:13.720204+00:00
-- url     : https://prove2.me/theorems/8a486c83-2e1a-5442-a939-5ba1a4e29111
-- title:
--   Example: tendsto sum one div at Top
-- statement:
--   The sums `∑_{k < n} 1 / ((N + k) (L + 1))` diverge, by comparison with the harmonic series.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L340-L354
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L340-L354

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.tendsto_sum_one_div_atTop {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, 1 / (((N : ℝ) + k) * (L + 1))) atTop atTop := by sorry
