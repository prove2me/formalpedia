-- Prove2me | Theorems.hex_50.hex_4e.Thm_Besicovitch_exists_continuum_surgery_open_holes
-- name    : Besicovitch.exists_continuum_surgery_open_holes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:13:52.600254+00:00
-- url     : https://prove2.me/theorems/504e4bec-c3bb-5107-9aa1-20e8d598c876
-- title:
--   Besicovitch: exists continuum surgery open holes
-- statement:
--   Surgery for arbitrary countably many open holes. The part not inherited from the old
--   continuum outside the holes has measure strictly smaller than the preserved diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ContinuumSurgery.lean#L1195-L1264
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ContinuumSurgery.lean#L1195-L1264

module
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Convex.Hull
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Definitions.hex_e0.hex_a0.Def_Besicovitch_Rectifiability_HoleMerging
public import Mathlib.Topology.MetricSpace.Closeds
public import Definitions.hex_c3.hex_1c.Def_Besicovitch_Rectifiability_ContinuumSurgery
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Besicovitch.exists_continuum_surgery_open_holes [CompleteSpace E] {iota : Type*}
    [Countable iota]
    {C : Set E} (hCcompact : IsCompact C) (hCconnected : IsConnected C)
    {x y : E} (hxC : x ∈ C) (hyC : y ∈ C)
    (hxy : edist x y = Metric.ediam C) (U : iota → Set E)
    (hUopen : ∀ i, IsOpen (U i))
    (hsum : (∑' i, Metric.ediam (U i)) < Metric.ediam C) :
    ∃ D : Set E,
      IsCompact D ∧ IsConnected D ∧ x ∈ D ∧ y ∈ D ∧
        Metric.ediam D = Metric.ediam C ∧ D ⊆ closure (convexHull ℝ C) ∧
        μH[1] (D \ (C \ ⋃ i, U i)) < Metric.ediam C ∧
        μH[1] (D ∩ ⋃ i, U i) < Metric.ediam C ∧
        μH[1] D ≤ μH[1] (C \ ⋃ i, U i) + Metric.ediam C := by sorry
