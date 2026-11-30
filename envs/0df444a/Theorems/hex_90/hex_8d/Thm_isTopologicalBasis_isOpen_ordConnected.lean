-- Prove2me | Theorems.hex_90.hex_8d.Thm_isTopologicalBasis_isOpen_ordConnected
-- name    : isTopologicalBasis_isOpen_ordConnected
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:33.651055+00:00
-- url     : https://prove2.me/theorems/908df88e-3090-41a4-af4e-f4767fb63254
-- title:
--   is Topological Basis is Open ord Connected
-- statement:
--   The source theorem `isTopologicalBasis_isOpen_ordConnected` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Order/Separable.lean#L55-L61

import Mathlib.Topology.Order.T5

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-!
# Hereditary separability of linear orders

In this file we prove some results about a separable linearly ordered topological space.

## Main results

* `exists_isOpen_ordConnected_mem_subset`: every point of an open set has an open order connected
  neighbourhood contained in that set.
* `isTopologicalBasis_isOpen_ordConnected`: the open order connected sets form a topological basis.
* `countable_ofPred_isolated_subtype`: in a separable linearly ordered topological space, the
  points of a subset that are isolated in the subspace topology form a countable set.
* `countable_ofPred_isolated_within`: the same statement for the points `x ∈ s` with
  `𝓝[s \ {x}] x = ⊥`, as a set in `α`.
* `Set.separableSpace`: a separable linearly ordered topological space is hereditarily separable.

## TODO

Define the class of GO-spaces and generalize the hereditary separability result.

-/

public section

open Filter Set TopologicalSpace
open scoped Topology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

theorem isTopologicalBasis_isOpen_ordConnected :
    IsTopologicalBasis {V : Set α | IsOpen V ∧ V.OrdConnected} := by sorry
