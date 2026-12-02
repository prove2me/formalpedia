-- Prove2me | Theorems.hex_78.hex_99.Thm_Besicovitch_measurableSet_iUnion_range_of_lipschitz
-- name    : Besicovitch.measurableSet_iUnion_range_of_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:11.491814+00:00
-- url     : https://prove2.me/theorems/7899d60a-d16f-5243-a737-8f146763e346
-- title:
--   Besicovitch: measurable Set i Union range of lipschitz
-- statement:
--   A countable union of ranges of Lipschitz curves is measurable.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Decomposition.lean#L32-L43
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Decomposition.lean#L32-L43

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Order.IsLUB
public import Definitions.hex_c9.hex_cf.Def_Besicovitch_Rectifiability_Decomposition
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.measurableSet_iUnion_range_of_lipschitz {f : ℕ → ℝ → X}
    (hf : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) :
    MeasurableSet (⋃ i, range (f i)) := by sorry
