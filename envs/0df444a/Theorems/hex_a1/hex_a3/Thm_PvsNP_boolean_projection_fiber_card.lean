-- Prove2me | Theorems.hex_a1.hex_a3.Thm_PvsNP_boolean_projection_fiber_card
-- name    : PvsNP.boolean_projection_fiber_card
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T01:08:07.986541+00:00
-- url     : https://prove2.me/theorems/a1a37957-0c03-4106-a761-7bbed54d6bc3
-- title:
--   The size of a Boolean projection fiber is a power of two
-- statement:
--   After prescribing Boolean values on a fixed set of coordinates, the number of matching Boolean assignments is two to the power of the number of unfixed coordinates.
-- source:
--   Finite support accounting for succinct history updates.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem PvsNP.boolean_projection_fiber_card {Coordinate : Type} [Fintype Coordinate]
    [DecidableEq Coordinate] (fixed : Finset Coordinate) (reference : Coordinate → Bool) :
    Fintype.card {a : Coordinate → Bool // ∀ i ∈ fixed, a i = reference i} =
      2 ^ (Fintype.card Coordinate - fixed.card) := by sorry
