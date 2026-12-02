-- Prove2me | Theorems.hex_b2.hex_55.Thm_Besicovitch_measurableSet_finiteBallUnion
-- name    : Besicovitch.measurableSet_finiteBallUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:36.094918+00:00
-- url     : https://prove2.me/theorems/b255cc4d-8d18-5533-9290-59634343b0f1
-- title:
--   Besicovitch: measurable Set finite Ball Union
-- statement:
--   A finite ball union is measurable in the Borel measurable structure.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L96-L99
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L96-L99

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]

theorem Besicovitch.measurableSet_finiteBallUnion {support : Finset ι} [MeasurableSpace X]
    [OpensMeasurableSpace X] (center : support → X) (radius : support → ℝ) :
    MeasurableSet (finiteBallUnion support center radius) := by sorry
