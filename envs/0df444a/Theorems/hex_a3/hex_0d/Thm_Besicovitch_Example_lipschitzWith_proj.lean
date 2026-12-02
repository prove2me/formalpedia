-- Prove2me | Theorems.hex_a3.hex_0d.Thm_Besicovitch_Example_lipschitzWith_proj
-- name    : Besicovitch.Example.lipschitzWith_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:21.083263+00:00
-- url     : https://prove2.me/theorems/a30dd8a0-6a46-5ca6-90ad-172df4e731e2
-- title:
--   Example: lipschitz With proj
-- statement:
--   The first coordinate is `1`-Lipschitz.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L57-L63
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L57-L63

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.lipschitzWith_proj : LipschitzWith 1 (fun p : Plane ↦ p 0) := by sorry
