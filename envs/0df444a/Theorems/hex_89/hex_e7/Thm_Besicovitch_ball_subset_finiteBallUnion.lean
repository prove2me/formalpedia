-- Prove2me | Theorems.hex_89.hex_e7.Thm_Besicovitch_ball_subset_finiteBallUnion
-- name    : Besicovitch.ball_subset_finiteBallUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:30.563137+00:00
-- url     : https://prove2.me/theorems/89e792e4-575b-5523-ba0d-e7b6f909743e
-- title:
--   Besicovitch: ball subset finite Ball Union
-- statement:
--   Every supported ball lies in the corresponding finite ball union.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L41-L44
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L41-L44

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

theorem Besicovitch.ball_subset_finiteBallUnion {support : Finset ι} (center : support → X)
    (radius : support → ℝ) (i : support) :
    Metric.ball (center i) (radius i) ⊆ finiteBallUnion support center radius := by sorry
