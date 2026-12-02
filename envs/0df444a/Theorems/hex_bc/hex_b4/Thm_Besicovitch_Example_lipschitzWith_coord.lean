-- Prove2me | Theorems.hex_bc.hex_b4.Thm_Besicovitch_Example_lipschitzWith_coord
-- name    : Besicovitch.Example.lipschitzWith_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:54.964146+00:00
-- url     : https://prove2.me/theorems/bcb41317-0bbc-533c-b170-a56261fe550e
-- title:
--   Example: lipschitz With coord
-- statement:
--   Each coordinate of the plane is `1`-Lipschitz.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L77-L80
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L77-L80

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

theorem Besicovitch.Example.lipschitzWith_coord (i : Fin 2) : LipschitzWith 1 (fun p : Plane ↦ p i) := by sorry
