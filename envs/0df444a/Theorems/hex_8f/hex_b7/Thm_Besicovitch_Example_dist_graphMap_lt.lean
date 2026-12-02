-- Prove2me | Theorems.hex_8f.hex_b7.Thm_Besicovitch_Example_dist_graphMap_lt
-- name    : Besicovitch.Example.dist_graphMap_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:51.054127+00:00
-- url     : https://prove2.me/theorems/8fb72fe6-36d5-539d-ade4-d19c5c978e42
-- title:
--   Example: dist graph Map lt
-- statement:
--   A point of the level-`n` cell of `x` at horizontal distance `< θ * r` from `x` lies within
--   distance `r` of `graphMap x` on the graph, once `4 / (n + 1) ≤ 1 - θ` and
--   `cellLength (n + 1) < r`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/LowerDensity.lean#L51-L67
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/LowerDensity.lean#L51-L67

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c8.hex_9e.Def_Besicovitch_Example_LowerDensity
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.dist_graphMap_lt {θ r : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) {n : ℕ}
    (hn : 4 / ((n : ℝ) + 1) ≤ 1 - θ) (hrn : cellLength (n + 1) < r) {x y : ℝ}
    (hxy : cellIndex n x = cellIndex n y) (hd : |x - y| < θ * r) :
    dist (graphMap x) (graphMap y) < r := by sorry
