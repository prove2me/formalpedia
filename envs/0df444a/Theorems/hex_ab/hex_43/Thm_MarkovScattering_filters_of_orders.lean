-- Prove2me | Theorems.hex_ab.hex_43.Thm_MarkovScattering_filters_of_orders
-- name    : MarkovScattering.filters_of_orders
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:15:08.244956+00:00
-- url     : https://prove2.me/theorems/ab434bc0-08e6-4373-bdb1-078d9bd728b0
-- title:
--   Filtering an interleaving recovers its two disjoint orders
-- statement:
--   Let $A$ and $B$ be disjoint finite sets in a type with decidable equality, and let $u$ and $v$ list each element of $A$ and $B$ once, respectively. If $l$ is an order-preserving interleaving of $u$ and $v$, keeping the elements of $A$ in $l$ gives $u$ and keeping the complementary elements gives $v$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/Interleavings.lean#L118-L131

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

theorem MarkovScattering.filters_of_orders (A B : Finset V) (hAB : Disjoint A B)
    {u v l : List V} (hu : u ∈ orders A) (hv : v ∈ orders B) (hl : l ∈ shuffles u v) :
    l.filter (fun x => decide (x ∈ A)) = u ∧ l.filter (fun x => !decide (x ∈ A)) = v := by sorry
