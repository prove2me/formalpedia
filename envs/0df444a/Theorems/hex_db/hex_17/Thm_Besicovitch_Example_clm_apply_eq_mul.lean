-- Prove2me | Theorems.hex_db.hex_17.Thm_Besicovitch_Example_clm_apply_eq_mul
-- name    : Besicovitch.Example.clm_apply_eq_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:30.130777+00:00
-- url     : https://prove2.me/theorems/db17ca1f-a3c9-5aca-836e-bb28d785ddd5
-- title:
--   Example: clm apply eq mul
-- statement:
--   A linear map `ℝ → ℝ` is multiplication by its value at `1`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L121-L122
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L121-L122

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

theorem Besicovitch.Example.clm_apply_eq_mul (A : ℝ →L[ℝ] ℝ) (z : ℝ) : A z = z * A 1 := by sorry
