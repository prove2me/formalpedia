-- Prove2me | Theorems.hex_a8.hex_72.Thm_TopologicalSpace_IsTopologicalBasis_open_eq_sUnion_of_closure_subset
-- name    : TopologicalSpace.IsTopologicalBasis.open_eq_sUnion_of_closure_subset
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:19:18.793301+00:00
-- url     : https://prove2.me/theorems/a872f71f-d437-4d7d-9010-f97909462496
-- title:
--   Topological Space Is Topological Basis: open eq s Union of closure subset
-- statement:
--   The source theorem `TopologicalSpace.IsTopologicalBasis.open_eq_sUnion_of_closure_subset` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Separation/Regular.lean#L226-L232

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Rémy Degenne
-/

/-!
# A measurable space structure on the type of continuous maps

In this file we endow the type `C(X, Y)` of continuous maps from `X` to `Y` with the Borel
sigma-algebra coming from the compact-open topology. We show that, under some assumptions on
`X` and `Y`, this is equal to the restriction of the product sigma-algebra over `X → Y`. This
means that a function `g : Z → C(X, Y)` is measurable if and only if, for all `x : X`,
`z ↦ g z x` is measurable. We then use this to build a measurable equivalence between
`{f : X → Y // Continuous f}` and `C(X, Y)`.

## Main definition

* `MeasurableEquiv.continuousMapToFun X Y`: A measurable equivalence between
  `C(X, Y)` and `{f : X → Y // Continuous f}`.

## Main statements

* `borel_eq_iSup_comap_eval`: The sigma-algebra over `C(X, Y)` is the coarsest that makes
  the maps `f ↦ f x` measurable for all `x : X`.
* `measurable_iff_eval`: A function `g : Z → C(X, Y)` is measurable if and only if,
  for all `x : X`, `z ↦ g z x` is measurable.

## References

* <https://math.stackexchange.com/questions/4789531/when-does-the-borel-sigma-algebra-of-compact-convergence-coincide-with-the-pr>

## Tags

continuous map, sigma-algebra
-/


section P2MDirectedCover
open Set
variable {X : Type*} [TopologicalSpace X] {s : Set X}

end P2MDirectedCover

open TopologicalSpace

open Set
variable {α : Type*} [TopologicalSpace α] {B : Set (Set α)}

theorem TopologicalSpace.IsTopologicalBasis.open_eq_sUnion_of_closure_subset [RegularSpace α]
    (hB : IsTopologicalBasis B) {U : Set α} (hU : IsOpen U) :
    U = ⋃₀ {v | v ∈ B ∧ closure v ⊆ U} := by sorry
