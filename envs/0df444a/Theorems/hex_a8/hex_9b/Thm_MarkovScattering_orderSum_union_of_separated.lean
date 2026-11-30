-- Prove2me | Theorems.hex_a8.hex_9b.Thm_MarkovScattering_orderSum_union_of_separated
-- name    : MarkovScattering.orderSum_union_of_separated
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:17:48.355523+00:00
-- url     : https://prove2.me/theorems/a89b101f-d0e1-445b-a23f-f4f74605d87e
-- title:
--   Weighted order sums multiply on separated vertex sets
-- statement:
--   Let $A,B$ be disjoint vertex sets with no edges between them in a simple graph $G$, and let $D$ assign field-valued denominators to finite vertex sets. Assume $D$ is additive across separated pairs inside $A\cup B$ and nonzero on its nonempty subsets. If $F(S)$ is the sum over orders of $S$ of products of reciprocals of successive nonempty suffix denominators, then $F(A\cup B)=F(A)F(B)$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/GraphRecursion.lean#L45-L67

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
import Definitions.hex_65.hex_11.Def_MarkovScatteringPlanar_GraphRecursion
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle

set_option autoImplicit false

open MarkovScattering
open MarkovScattering
variable {V K : Type*} [DecidableEq V] [Field K]

theorem MarkovScattering.orderSum_union_of_separated (G : SimpleGraph V) (D : Finset V → K) {A B : Finset V}
    (hsep : Separated G A B) (hadd : AdditiveOn G D (A ∪ B)) (hnz : NonzeroOn D (A ∪ B)) :
    orderSum D (A ∪ B) = orderSum D A * orderSum D B := by sorry
