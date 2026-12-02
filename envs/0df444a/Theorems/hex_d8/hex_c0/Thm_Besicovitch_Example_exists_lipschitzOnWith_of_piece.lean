-- Prove2me | Theorems.hex_d8.hex_c0.Thm_Besicovitch_Example_exists_lipschitzOnWith_of_piece
-- name    : Besicovitch.Example.exists_lipschitzOnWith_of_piece
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:14.564903+00:00
-- url     : https://prove2.me/theorems/d8c0d2f2-9760-54e6-a283-5cf67ece6a73
-- title:
--   Example: exists lipschitz On With of piece
-- statement:
--   The conclusion on a single piece: if the curve over `P ⊆ f ⁻¹' Π` has positive
--   `μH[1]`-measure and the first coordinate is well approximated on `P` by a nonzero linear map,
--   then `g` is Lipschitz on the first coordinates of `P`, a set of positive measure.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L155-L180
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L155-L180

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

theorem Besicovitch.Example.exists_lipschitzOnWith_of_piece {K : ℝ≥0} {f : ℝ → Plane} (hf : LipschitzWith K f)
    {P : Set ℝ} (hP : P ⊆ f ⁻¹' besicovitchSet) {A : ℝ →L[ℝ] ℝ} (hA : A ≠ 0)
    (happ : ApproximatesLinearOn (fun t ↦ f t 0) A P (‖A‖₊ / 2))
    (hpos : 0 < μH[1] (f '' P)) :
    ∃ (L : ℝ≥0) (S : Set ℝ), S ⊆ Icc 0 1 ∧ 0 < volume S ∧
      LipschitzOnWith L besicovitchFun S := by sorry
