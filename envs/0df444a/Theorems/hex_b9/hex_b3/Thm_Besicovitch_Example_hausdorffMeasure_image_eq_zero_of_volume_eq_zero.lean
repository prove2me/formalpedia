-- Prove2me | Theorems.hex_b9.hex_b3.Thm_Besicovitch_Example_hausdorffMeasure_image_eq_zero_of_volume_eq_zero
-- name    : Besicovitch.Example.hausdorffMeasure_image_eq_zero_of_volume_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:58.856886+00:00
-- url     : https://prove2.me/theorems/b9b3a85c-e952-5b0c-9a27-484a6580514d
-- title:
--   Example: hausdorff Measure image eq zero of volume eq zero
-- statement:
--   A Lipschitz curve over a Lebesgue-null set is `μH[1]`-null.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L104-L108
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L104-L108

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

theorem Besicovitch.Example.hausdorffMeasure_image_eq_zero_of_volume_eq_zero {K : ℝ≥0} {f : ℝ → Plane}
    (hf : LipschitzWith K f) {N : Set ℝ} (hN : volume N = 0) : μH[1] (f '' N) = 0 := by sorry
