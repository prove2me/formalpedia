-- Prove2me | Theorems.hex_62.hex_15.Thm_MarkovScattering_WordPlanarTrees_orderSum_eq_branchSum
-- name    : MarkovScattering.WordPlanarTrees.orderSum_eq_branchSum
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:18:27.366736+00:00
-- url     : https://prove2.me/theorems/62159e8c-0948-55a2-b87b-8dcc36101df8
-- title:
--   The weighted order sum equals the weighted planar branch sum
-- statement:
--   Let $S$ be an interval of $m$ gap labels and $D$ assign field-valued denominators to finite subsets. Assume $D$ is additive on separated subsets inside $S$ for the consecutive-label graph, and is nonzero on nonempty subsets of $S$. Then the order sum with all nonempty suffix denominators equals the sum of reciprocal branch weights of the ordered binary trees on $S$, including the root denominator.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/WordPlanarTrees.lean#L275-L299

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

theorem MarkovScattering.WordPlanarTrees.orderSum_eq_branchSum (D : Finset (Fin m) → K) (S : Finset (Fin m)) (hi : Interval S)
    (hadd : AdditiveOn (lineGraph m) D S) (hnz : NonzeroOn D S) :
    orderSum D S = branchSum D S := by sorry
