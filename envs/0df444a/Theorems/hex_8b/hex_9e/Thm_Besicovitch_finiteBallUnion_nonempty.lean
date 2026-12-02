-- Prove2me | Theorems.hex_8b.hex_9e.Thm_Besicovitch_finiteBallUnion_nonempty
-- name    : Besicovitch.finiteBallUnion_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:35.261103+00:00
-- url     : https://prove2.me/theorems/8b9ea151-d54a-5670-8188-16248fbb5484
-- title:
--   Besicovitch: finite Ball Union nonempty
-- statement:
--   A finite ball union is nonempty exactly when one supported radius is positive.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L53-L56
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L53-L56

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

theorem Besicovitch.finiteBallUnion_nonempty {support : Finset ι} {center : support → X}
    {radius : support → ℝ} :
    (finiteBallUnion support center radius).Nonempty ↔ ∃ i : support, 0 < radius i := by sorry
