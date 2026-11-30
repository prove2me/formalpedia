-- Prove2me | Theorems.hex_57.hex_b2.Thm_MarkovScattering_WordPlanarTrees_rootOrderSum_eq_amplitude
-- name    : MarkovScattering.WordPlanarTrees.rootOrderSum_eq_amplitude
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:19:15.468351+00:00
-- url     : https://prove2.me/theorems/57b2235c-79d4-5b0b-a5f4-5c6acc7c0c2d
-- title:
--   The root-order sum equals the planar tree amplitude
-- statement:
--   Let $S$ be a gap-label interval and $D$ a field-valued denominator additive across separated subsets inside $S$ in the consecutive-label graph, with $D(T)\ne0$ for every nonempty proper subset $T\subsetneq S$. The weighted order sum omitting the full-set denominator equals the planar binary tree amplitude on $S$, whose weight for each tree is the product of the reciprocals of its proper internal channel denominators.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/WordPlanarTrees.lean#L301-L323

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
variable {K : Type*} [Field K]

theorem MarkovScattering.WordPlanarTrees.rootOrderSum_eq_amplitude (D : Finset (Fin m) → K) (S : Finset (Fin m))
    (hi : Interval S) (hadd : AdditiveOn (lineGraph m) D S)
    (hnz : ∀ ⦃T : Finset (Fin m)⦄, T ⊂ S → T.Nonempty → D T ≠ 0) :
    rootOrderSum D S = amplitude D S := by sorry
