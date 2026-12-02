-- Prove2me | Theorems.hex_90.hex_fc.Thm_Besicovitch_Example_graphMap_eq_of_mem
-- name    : Besicovitch.Example.graphMap_eq_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:54.848923+00:00
-- url     : https://prove2.me/theorems/90fc0246-d174-5e33-8003-a53d0626aa8f
-- title:
--   Example: graph Map eq of mem
-- statement:
--   A point of Besicovitch's set is the graph point over its first coordinate.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L60-L61
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L60-L61

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.graphMap_eq_of_mem {p : Plane} (hp : p ∈ besicovitchSet) : graphMap (p 0) = p := by sorry
