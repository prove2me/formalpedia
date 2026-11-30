-- Prove2me | Theorems.hex_b7.hex_f7.Thm_MarkovScattering_sum_orders_interleavings
-- name    : MarkovScattering.sum_orders_interleavings
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:16:54.689509+00:00
-- url     : https://prove2.me/theorems/b7f7f187-7d83-4f7c-b901-0f5694becd7b
-- title:
--   Decompose a sum over orders into sums over interleavings
-- statement:
--   For disjoint finite sets $A,B$ in a type $V$ with decidable equality and any function $f$ from lists in $V$ to an additive commutative monoid, the sum of $f$ over orders of $A\cup B$ equals the sum over orders $u$ of $A$, orders $v$ of $B$, and interleavings $l$ of $u,v$ of $f(l)$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/Interleavings.lean#L176-L190

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings

set_option autoImplicit false

open MarkovScattering
open scoped BigOperators
open MarkovScattering
variable {V K : Type*} [DecidableEq V]

theorem MarkovScattering.sum_orders_interleavings [AddCommMonoid K] (f : List V → K)
    (A B : Finset V) (hAB : Disjoint A B) :
    (∑ l ∈ orders (A ∪ B), f l) =
      ∑ u ∈ orders A, ∑ v ∈ orders B, ∑ l ∈ shuffles u v, f l := by sorry
