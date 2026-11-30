-- Prove2me | Theorems.hex_c6.hex_fd.Thm_MarkovScattering_WordPlanarTrees_mem_trees
-- name    : MarkovScattering.WordPlanarTrees.mem_trees
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:15:38.524919+00:00
-- url     : https://prove2.me/theorems/c6fd7b1b-b806-5d9f-b259-41044a7a4b4a
-- title:
--   The recursive tree enumeration lists exactly the ordered trees
-- statement:
--   Let $S$ be a finite set of gap labels in $\{0,\ldots,m-1\}$ and $T$ a planar binary tree with internal gap labels. The recursively enumerated family on $S$ contains $T$ exactly when $T$ is ordered on $S$: a tip uses the empty set, and a branch chooses a root label $a\in S$ and ordered left and right trees on the portions of $S$ below and above $a$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/WordPlanarTrees.lean#L139-L174

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Logic.Relation
import Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
import Definitions.hex_65.hex_11.Def_MarkovScatteringPlanar_GraphRecursion
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle
import Definitions.hex_02.hex_fa.Def_MarkovScatteringPlanar_WordChain
import Definitions.hex_59.hex_ca.Def_MarkovScatteringPlanar_WordGeometry
import Definitions.hex_45.hex_af.Def_MarkovScatteringPlanar_WordPlanarTrees

set_option autoImplicit false

open MarkovScattering
open scoped BigOperators
open MarkovScattering.WordPlanarTrees
open WordGeometry
variable {m : ℕ}

theorem MarkovScattering.WordPlanarTrees.mem_trees (T : Tree m) (S : Finset (Fin m)) : T ∈ trees S ↔ OrderedOn T S := by sorry
