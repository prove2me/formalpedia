-- Prove2me | Theorems.hex_9a.hex_6c.Thm_Besicovitch_exists_countable_disjoint_subfamily
-- name    : Besicovitch.exists_countable_disjoint_subfamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:46.000874+00:00
-- url     : https://prove2.me/theorems/9a6c2d04-bfcb-5549-a222-550737913af0
-- title:
--   Besicovitch: exists countable disjoint subfamily
-- statement:
--   A uniformly bounded family of nonempty bounded open sets has a countable disjoint subfamily
--   meeting every member at a scale larger than half its diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Selection.lean#L29-L53
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Selection.lean#L29-L53

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.Algebra.Module.PerfectSpace
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
set_option autoImplicit false
@[expose] public section
public section
open Bornology Set
open Besicovitch
variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X] [PerfectSpace X]

theorem Besicovitch.exists_countable_disjoint_subfamily
    (family : Set (Set X))
    (hopen : ∀ V ∈ family, IsOpen V)
    (hnonempty : ∀ V ∈ family, V.Nonempty)
    (hbounded : ∀ V ∈ family, IsBounded V)
    (R : ℝ) (hdiam : ∀ V ∈ family, Metric.diam V ≤ R) :
    ∃ chosen ⊆ family, chosen.PairwiseDisjoint id ∧ chosen.Countable ∧
      ∀ V ∈ family, ∃ W ∈ chosen,
        (V ∩ W).Nonempty ∧ Metric.diam V < 2 * Metric.diam W := by sorry
