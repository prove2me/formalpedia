-- Prove2me | Theorems.hex_58.hex_86.Thm_Besicovitch_Example_measurableSet_besicovitchSet
-- name    : Besicovitch.Example.measurableSet_besicovitchSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:08.906311+00:00
-- url     : https://prove2.me/theorems/58860a4b-5e28-5044-9240-61dab4a41b7b
-- title:
--   Example: measurable Set besicovitch Set
-- statement:
--   Besicovitch's set is measurable.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L64-L72
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L64-L72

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

theorem Besicovitch.Example.measurableSet_besicovitchSet : MeasurableSet besicovitchSet := by sorry
