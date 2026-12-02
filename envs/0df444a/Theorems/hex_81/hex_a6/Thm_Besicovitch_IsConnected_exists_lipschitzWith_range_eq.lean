-- Prove2me | Theorems.hex_81.hex_a6.Thm_Besicovitch_IsConnected_exists_lipschitzWith_range_eq
-- name    : Besicovitch.IsConnected.exists_lipschitzWith_range_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:11.076217+00:00
-- url     : https://prove2.me/theorems/81a6bf44-7bc6-53ad-a0ea-890edf25d92c
-- title:
--   Is Connected: exists lipschitz With range eq
-- statement:
--   **Eilenberg--Harrold.** A compact connected set of finite length is the range of a
--   global Lipschitz curve.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/FiniteContinuum.lean#L699-L715
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/FiniteContinuum.lean#L699-L715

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

theorem Besicovitch.IsConnected.exists_lipschitzWith_range_eq [CompleteSpace E]
    {s : Set E} (hs : IsConnected s)
    (hsc : IsCompact s) (hmeasure : μH[1] s ≠ ∞) :
    ∃ K : ℝ≥0, ∃ f : ℝ → E,
      LipschitzWith K f ∧ range f = s := by sorry
