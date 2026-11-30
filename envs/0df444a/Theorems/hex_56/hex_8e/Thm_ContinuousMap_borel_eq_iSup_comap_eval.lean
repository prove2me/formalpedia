-- Prove2me | Theorems.hex_56.hex_8e.Thm_ContinuousMap_borel_eq_iSup_comap_eval
-- name    : ContinuousMap.borel_eq_iSup_comap_eval
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:13:02.240976+00:00
-- url     : https://prove2.me/theorems/568e293e-32f5-5e7c-9d8a-df8ebe9b6c78
-- title:
--   Continuous Map: borel eq i Sup comap eval
-- statement:
--   The source theorem `ContinuousMap.borel_eq_iSup_comap_eval` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/BorelSpace/ContinuousMap.lean#L73-L145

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

namespace TopologicalSpace
section P2MContinuousMapHelpers
open Set
variable {α : Type*} [TopologicalSpace α] {B : Set (Set α)}

end P2MContinuousMapHelpers
end TopologicalSpace

open MeasurableSpace TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable [SecondCountableTopology X] [SecondCountableTopology Y]
  [LocallyCompactSpace X] [RegularSpace Y]

open ContinuousMap

theorem ContinuousMap.borel_eq_iSup_comap_eval :
    borel C(X, Y) = ⨆ x : X, (borel Y).comap fun f ↦ f x := by sorry
