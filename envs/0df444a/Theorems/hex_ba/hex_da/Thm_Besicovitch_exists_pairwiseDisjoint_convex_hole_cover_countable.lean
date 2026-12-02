-- Prove2me | Theorems.hex_ba.hex_da.Thm_Besicovitch_exists_pairwiseDisjoint_convex_hole_cover_countable
-- name    : Besicovitch.exists_pairwiseDisjoint_convex_hole_cover_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:13:56.753745+00:00
-- url     : https://prove2.me/theorems/badaa1b9-9765-5209-8a51-dca17ae5e351
-- title:
--   Besicovitch: exists pairwise Disjoint convex hole cover countable
-- statement:
--   A countable family of open holes has a pairwise-disjoint open convex enlargement whose
--   total diameter is no larger.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ContinuumSurgery.lean#L1137-L1191
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ContinuumSurgery.lean#L1137-L1191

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
omit [MeasurableSpace E] [BorelSpace E]

theorem Besicovitch.exists_pairwiseDisjoint_convex_hole_cover_countable
    {iota : Type*} [Countable iota] (U : iota → Set E)
    (hUopen : ∀ i, IsOpen (U i))
    (hsum : (∑' i, Metric.ediam (U i)) ≠ ∞) :
    ∃ W : Set (Set E),
      W.Countable ∧ W.PairwiseDisjoint id ∧
        (∀ V : W, IsOpen (V : Set E) ∧
          Convex ℝ (V : Set E) ∧
          IsBounded (V : Set E)) ∧
        (⋃ i, U i) ⊆ ⋃ V : W, (V : Set E) ∧
        (∑' V : W, Metric.ediam (V : Set E)) ≤
          ∑' i, Metric.ediam (U i) := by sorry
