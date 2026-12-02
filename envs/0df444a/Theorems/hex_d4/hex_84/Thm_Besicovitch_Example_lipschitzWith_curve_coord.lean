-- Prove2me | Theorems.hex_d4.hex_84.Thm_Besicovitch_Example_lipschitzWith_curve_coord
-- name    : Besicovitch.Example.lipschitzWith_curve_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:10.694514+00:00
-- url     : https://prove2.me/theorems/d484cb0c-aa35-5ad5-bdc3-bde52655185d
-- title:
--   Example: lipschitz With curve coord
-- statement:
--   A coordinate of a `K`-Lipschitz curve is `K`-Lipschitz.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L83-L86
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L83-L86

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

theorem Besicovitch.Example.lipschitzWith_curve_coord {K : ℝ≥0} {f : ℝ → Plane} (hf : LipschitzWith K f)
    (i : Fin 2) : LipschitzWith K fun t ↦ f t i := by sorry
