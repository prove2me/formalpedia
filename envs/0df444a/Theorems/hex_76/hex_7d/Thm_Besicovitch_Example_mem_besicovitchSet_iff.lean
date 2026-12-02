-- Prove2me | Theorems.hex_76.hex_7d.Thm_Besicovitch_Example_mem_besicovitchSet_iff
-- name    : Besicovitch.Example.mem_besicovitchSet_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:29.914146+00:00
-- url     : https://prove2.me/theorems/767de067-22fa-5395-a468-0d4b65d97d3b
-- title:
--   Example: mem besicovitch Set iff
-- statement:
--   Membership in Besicovitch's set in terms of coordinates.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L51-L57
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L51-L57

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

theorem Besicovitch.Example.mem_besicovitchSet_iff {p : Plane} :
    p ∈ besicovitchSet ↔ p 0 ∈ Icc (0:ℝ) 1 ∧ p 1 = besicovitchFun (p 0) := by sorry
