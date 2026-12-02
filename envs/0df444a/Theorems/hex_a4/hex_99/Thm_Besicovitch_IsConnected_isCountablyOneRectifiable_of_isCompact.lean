-- Prove2me | Theorems.hex_a4.hex_99.Thm_Besicovitch_IsConnected_isCountablyOneRectifiable_of_isCompact
-- name    : Besicovitch.IsConnected.isCountablyOneRectifiable_of_isCompact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:14.407807+00:00
-- url     : https://prove2.me/theorems/a49926d7-3ef0-571f-962c-87ccc7ac77a7
-- title:
--   Is Connected: is Countably One Rectifiable of is Compact
-- statement:
--   A compact connected set of finite Hausdorff one-measure is countably
--   one-rectifiable.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/FiniteContinuum.lean#L719-L725
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/FiniteContinuum.lean#L719-L725

module
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Definitions.hex_2a.hex_4f.Def_Besicovitch_Rectifiability_FiniteContinuum
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal unitInterval
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace E] [BorelSpace E]

theorem Besicovitch.IsConnected.isCountablyOneRectifiable_of_isCompact [CompleteSpace E] {s : Set E}
    (hs : IsConnected s) (hsc : IsCompact s) (hmeasure : μH[1] s ≠ ∞) :
    IsCountablyOneRectifiable s := by sorry
