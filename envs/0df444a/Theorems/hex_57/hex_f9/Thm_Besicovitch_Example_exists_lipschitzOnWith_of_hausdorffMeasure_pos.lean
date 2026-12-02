-- Prove2me | Theorems.hex_57.hex_f9.Thm_Besicovitch_Example_exists_lipschitzOnWith_of_hausdorffMeasure_pos
-- name    : Besicovitch.Example.exists_lipschitzOnWith_of_hausdorffMeasure_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:47.881194+00:00
-- url     : https://prove2.me/theorems/57f9f550-57c5-5413-b57a-dc309ce5b271
-- title:
--   Example: exists lipschitz On With of hausdorff Measure pos
-- statement:
--   **Reduction.** A Lipschitz curve meeting Besicovitch's set in positive `μH[1]`-measure
--   yields a subset of `[0, 1]` of positive Lebesgue measure on which `g` is Lipschitz.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L186-L260
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L186-L260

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

theorem Besicovitch.Example.exists_lipschitzOnWith_of_hausdorffMeasure_pos {K : ℝ≥0} {f : ℝ → Plane}
    (hf : LipschitzWith K f) (hpos : 0 < μH[1] (range f ∩ besicovitchSet)) :
    ∃ (L : ℝ≥0) (A : Set ℝ), A ⊆ Icc 0 1 ∧ 0 < volume A ∧
      LipschitzOnWith L besicovitchFun A := by sorry
