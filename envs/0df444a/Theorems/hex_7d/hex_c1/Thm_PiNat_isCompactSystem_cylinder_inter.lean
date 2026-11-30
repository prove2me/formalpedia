-- Prove2me | Theorems.hex_7d.hex_c1.Thm_PiNat_isCompactSystem_cylinder_inter
-- name    : PiNat.isCompactSystem_cylinder_inter
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:13:02.942373+00:00
-- url     : https://prove2.me/theorems/7dc12020-5664-55cb-b8d5-dc8577f070a5
-- title:
--   Pi Nat: is Compact System cylinder inter
-- statement:
--   The source theorem `PiNat.isCompactSystem_cylinder_inter` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/AnalyticSetPolish.lean#L100-L141

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Order.CountableSupClosed
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Analytic sets of a Polish space as analytic sets for a paving

We prove that in a Polish space, the analytic sets (`MeasureTheory.AnalyticSet`, the continuous
images of `ℕ → ℕ`) are the sets that are analytic for the paving of closed sets
(`MeasureTheory.IsPavingAnalytic`).

## Main statements

* `PiNat.isCompactSystem_cylinder_inter`: the intersections of the cylinders of `Π n, E n` with a
  closed set form a compact system.
* `MeasureTheory.AnalyticSet.isPavingAnalytic_isClosed`: in a Hausdorff space, an analytic set is
  analytic for the paving of closed sets.
* `MeasureTheory.AnalyticSet.prod`: the product of two analytic sets is analytic.
* `MeasureTheory.IsPavingAnalytic.analyticSet`: in a Hausdorff space, a set that is analytic for a
  paving of analytic sets is analytic.
* `MeasureTheory.analyticSet_iff_isPavingAnalytic_isClosed`: in a Polish space, a set is analytic
  if and only if it is analytic for the paving of closed sets.

## Implementation notes

For the first direction, we write an analytic set `s` as the range of a continuous map
`f : (ℕ → ℕ) → X`. The graph of `f` is the intersection over `n` of the unions of the products
`closure (f '' C) ×ˢ C`, where `C` ranges over the cylinders of length `n`. The cylinders form a
compact system, and `s` is the projection of the graph.

For the converse, we write `s` as the projection of `⋂ n, ⋃ m, A n m ×ˢ K n m`. A point `x` is in
`s` if and only if there is `σ : ℕ → ℕ` such that `x ∈ A n (σ n)` for all `n` and the sets
`K n (σ n)` have a common point. Since the sets `K n m` belong to a compact system, the second
condition defines a closed set `S` of sequences. Hence `s` is the projection of the set
`⋂ n, ⋃ m, A n m ×ˢ {σ ∈ S | σ n = m}`, which is analytic.
-/


open Set Filter Topology

/-! ### Cylinders in spaces of sequences -/

open PiNat

open Set Topology

variable {E : ℕ → Type*}

theorem PiNat.isCompactSystem_cylinder_inter [∀ n, TopologicalSpace (E n)]
    [∀ n, DiscreteTopology (E n)] {S : Set (∀ n, E n)} (hS : IsClosed S) :
    IsCompactSystem {s : Set (∀ n, E n) | ∃ x n, s = cylinder x n ∩ S} := by sorry
