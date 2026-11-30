-- Prove2me | Theorems.hex_d9.hex_d3.Thm_MarkovScattering_orders_union_eq
-- name    : MarkovScattering.orders_union_eq
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:14:59.926811+00:00
-- url     : https://prove2.me/theorems/d9d368a7-5a16-552e-a188-3b79dfd0e388
-- title:
--   Orders of a disjoint union are interleavings of the component orders
-- statement:
--   For disjoint finite sets $A$ and $B$ in a type with decidable equality, the orders of $A\cup B$ are exactly the order-preserving interleavings of an order of $A$ with an order of $B$. An order lists each member exactly once.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/Interleavings.lean#L133-L174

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

theorem MarkovScattering.orders_union_eq (A B : Finset V) (hAB : Disjoint A B) :
    orders (A ∪ B) = ((orders A) ×ˢ (orders B)).biUnion
      (fun uv => shuffles uv.1 uv.2) := by sorry
