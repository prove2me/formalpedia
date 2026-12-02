-- Prove2me | Theorems.hex_b3.hex_ad.Thm_Besicovitch_ediam_finiteBallUnion_le
-- name    : Besicovitch.ediam_finiteBallUnion_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:34.371193+00:00
-- url     : https://prove2.me/theorems/b3adf902-1e9a-56a7-a3c7-cb6919750c68
-- title:
--   Besicovitch: ediam finite Ball Union le
-- statement:
--   The extended diameter of a finite ball union is bounded by its center-radius maximum.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L67-L93
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L67-L93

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

theorem Besicovitch.ediam_finiteBallUnion_le {support : Finset ι} (hsupport : support.Nonempty)
    (center : support → X) (radius : support → ℝ) :
    Metric.ediam (finiteBallUnion support center radius) ≤
      ENNReal.ofReal (support.attach.sup' hsupport.attach fun i ↦
        support.attach.sup' hsupport.attach fun j ↦
          dist (center i) (center j) + radius i + radius j) := by sorry
