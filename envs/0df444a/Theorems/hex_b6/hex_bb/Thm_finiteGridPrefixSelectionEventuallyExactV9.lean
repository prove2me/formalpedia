-- Prove2me | Theorems.hex_b6.hex_bb.Thm_finiteGridPrefixSelectionEventuallyExactV9
-- name    : finiteGridPrefixSelectionEventuallyExactV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:59:09.162524+00:00
-- url     : https://prove2.me/theorems/b6bbad8e-71ba-5070-b6dc-fa57171dcad5
-- title:
--   Fine grid prefix tests eventually select the exact point set at a time cut
-- statement:
--   For a finite collection of point times, selecting cells by whether their left endpoint is below the cut eventually selects precisely the points at or below the cut, including any point exactly at the cut.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
open Filter Set Topology
open scoped NNReal
set_option autoImplicit false

theorem finiteGridPrefixSelectionEventuallyExactV9
    {E : Type} (F : Finset E) (label : E → NNReal)
    (lower : Nat → E → NNReal) (width : Nat → NNReal)
    (hWidth : Tendsto width atTop (nhds 0))
    (hCell : ∀ n a, a ∈ F → lower n a < label a ∧ label a ≤ lower n a + width n)
    (t : NNReal) :
    ∀ᶠ n in atTop, ∀ a ∈ F, lower n a < t ↔ label a ≤ t := by sorry
