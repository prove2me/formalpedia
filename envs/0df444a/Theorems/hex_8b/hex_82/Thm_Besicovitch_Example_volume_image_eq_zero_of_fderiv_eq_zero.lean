-- Prove2me | Theorems.hex_8b.hex_82.Thm_Besicovitch_Example_volume_image_eq_zero_of_fderiv_eq_zero
-- name    : Besicovitch.Example.volume_image_eq_zero_of_fderiv_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:59.958486+00:00
-- url     : https://prove2.me/theorems/8b828d0f-287a-5ae4-a5cb-b5af1cfa451e
-- title:
--   Example: volume image eq zero of fderiv eq zero
-- statement:
--   The image of a set on which a real function has zero derivative is Lebesgue-null.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L111-L116
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L111-L116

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

theorem Besicovitch.Example.volume_image_eq_zero_of_fderiv_eq_zero {f₁ : ℝ → ℝ} {S : Set ℝ}
    (hS : ∀ t ∈ S, DifferentiableAt ℝ f₁ t ∧ fderiv ℝ f₁ t = 0) :
    volume (f₁ '' S) = 0 := by sorry
